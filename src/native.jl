# Lean's C ABI, initializer semantics and frontend snapshots are version specific.
const FRONTEND_REVISION = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"
const BRIDGE_DIR = joinpath(@__DIR__, "..", "native")
const FRONTEND_LOCK = ReentrantLock()

function checktoolchain(root)
    if !Sys.islinux() || Sys.WORD_SIZE != 64
        error("the Lean.jl native tools require 64-bit Linux")
    end
    lean = joinpath(root, "bin", "lean")
    if readchomp(`$lean --githash`) != FRONTEND_REVISION
        error("the Lean.jl native tools require the official Lean 4.36.0 toolchain")
    end
    return root
end

function toolchain(p::Project)
    paths = readlines(lakecmd(p, "env", "printenv", "LEAN_SYSROOT", "LEAN_PATH"))
    if length(paths) != 2
        error("Lake did not provide LEAN_SYSROOT and LEAN_PATH")
    end
    root = checktoolchain(realpath(first(paths)))
    paths = map(d -> abspath(p.dir, d), split(last(paths), ':'))
    return root, join(paths, ':')
end

function compiletool(dir, root, name, output, flags)
    lean = joinpath(root, "bin", "lean")
    lib = joinpath(root, "lib", "lean")
    inc = joinpath(root, "include")
    code = joinpath(dir, "$name.c")
    cmd = Cmd(`$lean -c $code $name.lean`; dir = BRIDGE_DIR)
    run(addenv(cmd, "LEAN_PATH" => nothing, "LEAN_SYSROOT" => root))
    binary = joinpath(dir, output)
    run(`cc -O2 -fPIC -fno-strict-aliasing -I$inc -o $binary $code -L$lib
        $flags -lleanshared -Wl,-rpath,$lib -Wl,-z,defs`)
    return binary
end

# Cache only the tool itself. Project dependencies and artifacts stay under Lake's control.
function cachedtool(root, name, output, flags, extra = "")
    inputs = (
        root, FRONTEND_REVISION, Sys.MACHINE, read(joinpath(BRIDGE_DIR, "$name.lean"), String),
        join(flags, '\0'), extra,
    )
    key = bytes2hex(sha256(join(inputs, '\0')))
    dir = joinpath(first(DEPOT_PATH), "scratchspaces", string(Base.PkgId(Lean).uuid), "frontend")
    path = joinpath(dir, "$key-$output")
    if !isfile(path)
        mkpath(dir)
        mktempdir(dir) do temp
            Base.Filesystem.rename(compiletool(temp, root, name, output, flags), path)
        end
    end
    return path
end

function bridgepath(root)
    shim = joinpath(BRIDGE_DIR, "bridge.c")
    flags = ["-shared", "-pthread", shim, "-lLeanExport"]
    return cachedtool(root, "JuliaLean", "libJuliaLean.so", flags, read(shim, String))
end

# Resolve elan in the target directory without loading the project twice.
function checkbuildcmd(project::Project, names, manifest)
    foreach(nameparts, names)
    root = checktoolchain(realpath(readchomp(Cmd(`lean --print-prefix`; dir = project.dir))))
    driver = cachedtool(root, "CheckBuild", "check-build", ["-lLake_shared", "-lLeanExport"])
    return Cmd(`$driver $manifest $root $names`; dir = project.dir)
end

function loadbridge(root)
    if any(p -> basename(p) == "libleanshared.so", Libdl.dllist())
        error("a Lean runtime is already loaded, start a fresh Julia process")
    end
    # Lean's interpreter resolves native declarations by symbol. Keep the
    # library and its worker alive until the process exits.
    lib = Libdl.dlopen(bridgepath(root), Libdl.RTLD_NOW | Libdl.RTLD_GLOBAL)
    return Libdl.dlsym(lib, :jllean_call)
end

struct NativeReply
    state::Ptr{Cvoid}
    data::Ptr{UInt8}
    size::Csize_t
end

# The worker owns all Lean objects. This handle owns exactly one reference.
mutable struct NativeHandle
    const call::Ptr{Cvoid}
    const state::Ptr{Cvoid}
    function NativeHandle(call, state)
        if state == C_NULL
            error("the Lean frontend did not return an environment")
        end
        return finalizer(releasehandle, new(call, state))
    end
end

Base.deepcopy_internal(h::NativeHandle, ::IdDict) = h

function releasehandle(h::NativeHandle)
    fn = h.call
    @ccall $fn(
        C_NULL::Cstring, h.state::Ptr{Cvoid}, C_NULL::Ptr{Cvoid}, C_NULL::Cstring,
        C_NULL::Cstring, C_NULL::Ptr{NativeReply}
    )::Cint
    return nothing
end

"""An error reported by the embedded Lean frontend, including its diagnostics."""
struct ElaborationError <: Exception
    message::String
end

Base.showerror(io::IO, e::ElaborationError) = print(io, e.message)

handleptr(::Nothing) = C_NULL
handleptr(h::NativeHandle) = h.state

function nativecall(fn, op, base, old, arg::AbstractString, source::AbstractString)
    if fn == C_NULL
        throw(ArgumentError("native environments cannot be transferred across Julia processes"))
    end
    answer = Ref{NativeReply}()
    status = GC.@preserve base old begin
        @ccall $fn(
            op::Cstring, handleptr(base)::Ptr{Cvoid}, handleptr(old)::Ptr{Cvoid},
            arg::Cstring, source::Cstring, answer::Ref{NativeReply}
        )::Cint
    end
    return unpackreply(status, answer)
end

# An owned output buffer lets the NDJSON reader consume the export without a string copy.
function unpackreply(status, answer)
    if status < 0
        error("Lean runtime initialization or request failed")
    end
    reply = answer[]
    bytes = unsafe_wrap(Vector{UInt8}, reply.data, Int(reply.size); own = true)
    if status != 0
        throw(ElaborationError(String(bytes)))
    end
    return reply.state, bytes
end
