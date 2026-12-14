"""
    Lean.Environment([project::Lean.Project], imports...; dir = pwd())

Import built modules into the official Lean 4.36.0 runtime inside Julia.
The first call fixes the project and imports for this process. Restart Julia
to change toolchains, imports or compiled dependencies. Use only trusted code.
"""
struct Environment
    project::Project
    imports::Tuple{Vararg{String}}
    handle::NativeHandle
end

const ROOT_ENV = Ref{Union{Nothing, Environment}}(nothing)

function Base.show(io::IO, env::Environment)
    return print(io, "Lean.Environment(", repr(env.project.dir), ", imports = ", env.imports, ")")
end

function initialenv(p, imports)
    root, path = toolchain(p)
    fn = loadbridge(root)
    header = join(("import $name\n" for name in imports))
    ptr, output = nativecall(fn, "start", nothing, nothing, path, header)
    env = Environment(p, imports, NativeHandle(fn, ptr))
    ROOT_ENV[] = env
    write(stderr, output)
    return env
end

function Environment(p::Project, names::AbstractString...)
    foreach(nameparts, names)
    imports = map(String, names)
    return lock(FRONTEND_LOCK) do
        env = ROOT_ENV[]
        if isnothing(env)
            return initialenv(p, imports)
        elseif env.project.dir != p.dir || env.imports != imports
            throw(ArgumentError("the Lean import graph is fixed, start a new Julia process to change it"))
        end
        return env
    end
end

function Environment(imports::AbstractString...; dir::AbstractString = pwd())
    return Environment(Project(dir), imports...)
end

function Base.haskey(env::Environment, name::AbstractString)
    nameparts(name)
    _, result = nativecall(env.handle.call, "contains", env.handle, nothing, name, "")
    return String(result) == "true"
end

function frontend(env, op, file, source, old)
    fn = env.handle.call
    state, output = nativecall(fn, op, env.handle, old, file, source)
    next = Environment(env.project, env.imports, NativeHandle(fn, state))
    if op == "run" || op == "edit"
        checkadditions(env, next)
    end
    return next, output
end

function checkadditions(base, next)
    _, bytes = nativecall(next.handle.call, "additions", next.handle, base.handle, "", "")
    if isempty(bytes)
        return
    end
    io = IOBuffer(bytes)
    roots = split(readline(io))
    state, _ = onlargestack(() -> checkedexport(io))
    verifyroots(state, roots)
    return
end

"""
    Lean.elaborate(env::Lean.Environment, source; stdout, filename = "<input>")

Elaborate commands in process, check new safe declarations in Julia and
return a new environment. Provide imports
when creating the base environment. On failure throw `Lean.ElaborationError`
with the Lean diagnostics. The original environment remains usable.
"""
function elaborate(env::Environment, source::AbstractString; stdout::IO = Base.stdout, filename = "<input>")
    next, output = frontend(env, "run", filename, source, nothing)
    write(stdout, output)
    return next
end

"""
    Lean.snapshot(env, declaration, declarations...) -> Lean.ImportedModule

Export selected declarations from a live environment with their dependencies
and independently verify them using the Julia kernel. No files are written.
"""
function snapshot(env::Environment, decl::AbstractString, more::AbstractString...)
    names = (decl, more...)
    foreach(nameparts, names)
    _, bytes = nativecall(env.handle.call, "export", env.handle, nothing, join(names, '\n'), "")
    state, groups = onlargestack(() -> checkedexport(IOBuffer(bytes)))
    return checkedmodule("JuliaInput", state, groups, names)
end

"""
    Lean.check(env::Lean.Environment, declaration, declarations...) -> Int

Recheck the requested declarations with Julia and return the checked group count.
"""
function check(env::Environment, decl::AbstractString, more::AbstractString...)
    return snapshot(env, decl, more...).groups
end
