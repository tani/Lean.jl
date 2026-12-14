"""
    Lean.Project(dir = pwd())

Remember an absolute working directory for Lake. The project configuration and
toolchain are resolved when each command runs. Only use trusted projects.
"""
struct Project
    dir::String
    function Project(dir::AbstractString = pwd())
        path = abspath(dir)
        if !isdir(path)
            throw(ArgumentError("no such Lean project directory: $path"))
        end
        return new(path)
    end
end

# Set the child's working directory before elan selects the toolchain. Never
# change Julia's working directory or parse the arguments through a shell.
function lakecmd(project::Project, args::AbstractString...)
    return Cmd(`lake $args`; dir = project.dir)
end

"""
    Lean.build([project::Lean.Project], args...; check_only = false, stdout, stderr) -> Lean.Project
    Lean.build(args...; dir = pwd(), stdout, stderr) -> Lean.Project

Run `lake build` with one argument per string and return the project on success.

With `check_only = true`, check root libraries with Lean 4.36.0 and skip linking.
Verify local safe declarations and their dependencies with the Julia kernel.
Use a regular build before importing the resulting artifacts for execution.
"""
function build(
        project::Project, args::AbstractString...; check_only::Bool = false,
        stdout::IO = Base.stdout, stderr::IO = Base.stderr
    )
    if check_only
        checklibraries(project, args, stdout, stderr)
    else
        run(pipeline(lakecmd(project, "build", args...); stdout, stderr))
    end
    return project
end

function build(args::AbstractString...; dir::AbstractString = pwd(), kwargs...)
    return build(Project(dir), args...; kwargs...)
end

"""
    Lean.elaborate([project::Lean.Project], source; stdout, stderr)
    Lean.elaborate(source; dir = pwd(), stdout, stderr)

Run a Lean source string in a fresh `lake env lean --stdin` process. Build
local imports first. Commands such as `#check` and `#eval` write to stdout.
An error in Lean throws `ProcessFailedException` after printing diagnostics.
"""
function elaborate(project::Project, source::AbstractString; stdout::IO = Base.stdout, stderr::IO = Base.stderr)
    cmd = lakecmd(project, "env", "lean", "--stdin")
    run(pipeline(cmd; stdin = IOBuffer(String(source)), stdout, stderr))
    return nothing
end

function elaborate(source::AbstractString; dir::AbstractString = pwd(), kwargs...)
    return elaborate(Project(dir), source; kwargs...)
end

"""
    lean"source"

Elaborate a literal Lean snippet in the current project at run time.
Each call starts a fresh Lean process. See [`Lean.elaborate`](@ref).
"""
macro lean_str(source::String)
    return :(elaborate($source))
end

"""
    Lean.ImportedModule

A Julia kernel environment for one checked export. `m.groups` counts declaration
groups. Test membership with `haskey(m, "Namespace.name")`. This snapshot stays
valid when the project is rebuilt and is independent of Lean's elaborator.
"""
struct ImportedModule
    name::String
    env::ExportEnv
    groups::Int
end

function Base.show(io::IO, m::ImportedModule)
    return print(io, "Lean.ImportedModule(", repr(m.name), ", ", m.groups, " declaration groups)")
end

# Match Lean's numeric components and escaped identifiers, including dots inside «...».
function namecomponent(part::AbstractString)
    if startswith(part, '«') && endswith(part, '»')
        return String(chop(part; head = 1, tail = 1))
    elseif isempty(part) || occursin(r"[«»\s]", part)
        throw(ArgumentError("invalid Lean name component: $(repr(part))"))
    elseif all(isdigit, part)
        return parse(Int, part)
    end
    return String(part)
end

function nameparts(name::AbstractString)
    if isempty(name) || startswith(name, "-") || occursin(r"[\r\n\x00]", name)
        throw(ArgumentError("expected a Lean name, got $(repr(name))"))
    end
    return NamePart[namecomponent(p) for p in eachsplit(name, r"\.(?![^«»]*»)")]
end

function Base.haskey(m::ImportedModule, name::AbstractString)
    id = Int32(1)
    for part in nameparts(name)
        id = get(m.env.parts, (id, part), Int32(0))
        if id == 0
            return false
        end
    end
    return haskey(m.env.declarations, id)
end

# A missing module makes leanexport exit with no output. Let open propagate
# that process failure before treating an empty successful export as invalid.
function checkexport(cmd)
    result = open(cmd) do io
        return eof(io) ? nothing : onlargestack(() -> checkedexport(io))
    end
    if isnothing(result)
        reject("empty export")
    end
    return result
end

# Lean 4.36 can panic yet exit successfully for unknown names, and skips unsafe
# constants. Require each requested name in the checked declaration table.
function exportcmd(project::Project, name::AbstractString, declarations)
    nameparts(name)
    foreach(nameparts, declarations)
    selection = isempty(declarations) ? () : ("--ignore-missing", "--", declarations...)
    return lakecmd(project, "env", "leanexport", name, selection...)
end

"""
    Lean.import_module([project::Lean.Project], name, declarations...) -> Lean.ImportedModule
    Lean.import_module(name, declarations...; dir = pwd()) -> Lean.ImportedModule

Stream a built module through `lake env leanexport` into the Julia checker.
Specify fully qualified declaration names to restrict the export to their
dependency closure. Otherwise the export includes imports and can be large.
A missing or unexported requested declaration throws `ArgumentError`.
"""
function import_module(project::Project, name::AbstractString, declarations::AbstractString...)
    env, groups = checkexport(exportcmd(project, name, declarations))
    return checkedmodule(name, env, groups, declarations)
end

function checkedmodule(name, env, groups, declarations)
    m = ImportedModule(String(name), env, groups)
    for decl in declarations
        if !haskey(m, decl)
            throw(ArgumentError("declaration $(repr(decl)) was not exported from $name"))
        end
    end
    return m
end

function import_module(name::AbstractString, declarations::AbstractString...; dir::AbstractString = pwd())
    return import_module(Project(dir), name, declarations...)
end

"""
    check(project::Lean.Project, module_name, declarations...) -> Int

Check a built module or selected declarations as in [`Lean.import_module`](@ref)
and return only the number of checked groups.
"""
function check(project::Project, module_name::AbstractString, declarations::AbstractString...)
    return import_module(project, module_name, declarations...).groups
end

# Match exporter IDs directly so private, numeric and escaped names survive the round trip.
function verifyroots(env, manifest)
    roots = 0
    for line in manifest
        id = name(env, parse(Int, line))
        if !haskey(env.declarations, id)
            reject("unchecked declaration in library export (name ID $line)")
        end
        roots += 1
    end
    return roots
end

function checklibraries(project, args, stdout, stderr)
    return mktempdir() do dir
        manifest = joinpath(dir, "roots")
        cmd = checkbuildcmd(project, args, manifest)
        env, groups = checkexport(pipeline(cmd; stderr))
        roots = verifyroots(env, eachline(manifest))
        println(stdout, "Julia kernel checked $roots declaration roots in $groups groups including dependencies")
    end
end
