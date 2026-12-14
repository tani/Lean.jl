# Lean.jl

Lean.jl is a Lean kernel checker written in Julia. It checks declarations from
`leanexport` NDJSON using normalization by evaluation.

Lean.jl has checked the complete Lean 4.36.0 Init, Std, and Mathlib exports.
See [Lean Kernel Arena PR #430](https://github.com/leanprover/lean-kernel-arena/pull/430)
for the Arena submission.

## Quick start

Lean.jl requires Julia 1.12.6 or later.

On ARM64 or x86-64 Linux, enter the Nix development shell from the repository
root. It provides Julia 1.14.0-beta2, elan, and perf. To produce an input, use
Lean 4.36.0's `leanexport` (NDJSON format 3.1.0).

```sh
nix develop
elan run leanprover/lean4:v4.36.0 leanexport Init > Init.ndjson
julia --project=. bin/check.jl Init.ndjson
```

Omit the filename to read from standard input. Exit codes `0`, `1`, `2`,
and `3` indicate acceptance, rejection, an unsupported case or resource
limit, and an internal error, respectively.

The same check from a `julia --project=.` session:

```julia-repl
julia> using Lean

julia> Lean.check("Init.ndjson")
```

`Lean.check` returns the number of declaration groups checked and throws
`Lean.Verdict` for rejected or unsupported exports. It also accepts an open
`IO` stream, which remains open after the call. Use `?Lean.check` for details.
The first import builds a package image with native code for common checking paths.
Julia compiles any remaining specializations as needed.

## Check a newly published library

Use the check-only build for a first pass over a trusted source checkout.
Run Julia with Lean.jl available. For example, with the Batteries v4.36.0
repository checked out next to Lean.jl:

```julia
using Lean

Lean.build("Batteries"; dir = "../batteries", check_only = true)
```

In the library directory, `Lean.build(; check_only = true)` selects the root
package's default `lean_lib` targets. Pass one or more library names to choose
explicitly. An unknown target, an empty library or no default libraries is an
error. Executables, arbitrary Lake targets, facets and CLI flags belong to the
ordinary `Lean.build` interface.

This mode runs the official Lean frontend and kernel on the requested library
graph. It asks Lake for elaboration artifacts and defers code generation for
modern `module` files whose importers only need public data. It keeps code
required for meta imports, private imports, legacy files and precompilation.
Lake still resolves dependencies and handles its normal build traces. The
driver never rewrites the lakefile. Treat new packages as executable code,
including during configuration, and isolate untrusted projects externally.

The driver then streams the local modules' safe declarations, including private
proofs, and their transitive dependencies to the Julia kernel. Success requires
the Julia checker to accept this export and find every requested declaration.
The driver writes Lake diagnostics to stderr and the kernel summary to stdout.
Unsafe and partial implementations are excluded as roots. References to
unsupported declarations can still cause verification to fail. As with ordinary
Lean, axioms and `sorry` can occur in accepted declarations. This checks source
and proof terms. It skips linking and tests. Exporting and independently
checking a large dependency closure can cost more than skipping code generation.

Run a regular `Lean.build` before using the generated files for execution,
the editor, or `Lean.import_module`. Lake can rebuild the affected modules
without a manual clean. Use a fresh checkout to avoid displacing an existing
full build.

The driver requires the official Lean 4.36.0 toolchain, 64-bit Linux and
`cc`. The first request compiles it into the Julia depot. This one-time cost
can exceed the savings on small projects. It works without starting an
embedded Lean session.

### Measure first-build cost

```sh
julia --startup-file=no --project=. bench/checkbuild.jl ../batteries Batteries 1
```

Run from Lean.jl. The benchmark uses `git archive` to extract the same HEAD
into a fresh directory per run. It reports driver preparation separately,
then measures ordinary and check-only builds of the same named library.
It compares the sets of generated module paths and reports output bytes and
C file counts. It assumes the default Lake build directory. Additional pairs
alternate the order. Installed toolchains, system caches and downloaded
dependencies may persist between runs.

## Build a Lean project from Julia

Run Julia with Lean.jl available in a trusted Lake project, for example the
directory created by `lake new demo` with Lean 4.36.0. Put `lake` on `PATH`.
When using elan, the project's `lean-toolchain` selects the toolchain.

```julia
using Lean

p = Lean.build()                    # build the default targets
Lean.build(p, "+Demo.Basic:olean")  # request a specific module facet
Lean.build(p, "--no-build")         # fail if anything needs rebuilding

lean"""
import Demo
#eval hello
"""

m = Lean.import_module(p, "Demo", "hello")
haskey(m, "hello")                  # true
Lean.check(p, "Demo", "hello")      # check again and return only the group count
```

From another directory, use `p = Lean.build(; dir = "path/to/demo")` or
construct `Lean.Project("path/to/demo")` without building. In a regular build, each
positional string is one argument to `lake build`. For example, `Lean.build("Mathlib")`
builds the Mathlib target in the current project. Lake handles dependencies,
incremental builds and native compilation.

The `lean"..."` literal uses the current directory. For a specific project or
dynamic source, use `Lean.elaborate(p, "import Demo\n#check hello")`. Each call
starts a fresh `lake env lean --stdin` process. Both `build` and `elaborate`
accept `stdout` and `stderr` streams and throw `ProcessFailedException` on
nonzero exit. Lake projects and Lean snippets can execute arbitrary code.

For ordinary `lake build` subprocesses, request Julia verification explicitly.
Rebuild after changing sources, then
use `Lean.import_module` to stream the built module from `lake env leanexport`
into a fresh Julia kernel. Pass fully qualified names to check just those
declarations and their dependencies. Omitting the names includes the entire
module and its imports, which can be large. The returned snapshot retains
the checked environment and its group count (`m.groups`). A requested name
missing from the checked export raises `ArgumentError`.

The standalone NDJSON checker and its package tests require only Julia.
Run the additional integration tests from the Lean.jl repository with
`julia --startup-file=no --project=. test/lake.jl` and Lean 4.36.0 on `PATH`.

## Keep Lean running inside Julia

The experimental embedded frontend uses the official **Lean 4.36.0** release
on 64-bit Linux. It requires a host C compiler (`cc`), POSIX threads and the
release's headers and libraries. The first `Lean.Environment` call builds a
small shared library in the Julia depot. Later processes reuse that library.
Ordinary package loading and the subprocess API never compile this bridge.

From the demo project above, in a fresh Julia process:

```julia
using Lean

p = Lean.build()
base = Lean.Environment(p, "Demo")
a = Lean.elaborate(base, "def answer : Nat := 42")
b = Lean.elaborate(a, "theorem correct : answer = 42 := by rfl")
Lean.elaborate(b, "#check correct\n#eval hello")
haskey(base, "answer")             # false
haskey(b, "correct")               # true
m = Lean.snapshot(b, "correct")    # Julia checks the dependency closure
haskey(m, "answer")                # true
Lean.check(b, "correct")           # recheck and return only the count
```

Supply module names when constructing the base environment. With no names,
Lean uses its default prelude. Each elaboration accepts commands, returns a new
environment and leaves its input usable. The official frontend checks its
declarations as usual. Both `elaborate(env, ...)` and `update!` also send new
safe declarations relative to the base and their dependencies to the Julia
kernel before publishing a snapshot. The selected NDJSON is buffered in
memory. Lean errors throw `Lean.ElaborationError`. Julia kernel errors throw
`Lean.Verdict`. These checks cannot undo IO that has already occurred.

**Use only trusted projects and source code.** Commands can perform IO or
terminate the Julia process. The embedded runtime shares Julia's working
directory. It pins one project and one ordered set of imports per process,
including their initializers and mapped regions. Constructing the same base
again returns the original snapshot. Restart Julia after rebuilding imports
or when switching projects or import lists. For isolated evaluations use
`Lean.elaborate(p, source)` or the `lean"..."` literal.

### Prove goals and search for instances in Julia

```julia
proof = Lean.prove(base, "both", "∀ (P Q : Prop), P → Q → P ∧ Q",
                   "intro P Q p q; constructor; assumption; exact q")
dict = Lean.synthesize(proof, "listEq", "DecidableEq (List Nat)")
Lean.elaborate(dict, "#check both\n#check listEq")
```

The Julia interpreter accepts `intro`, `apply`, `exact`, `assumption`, `constructor`,
`rfl` and `infer_instance`. Use newlines or semicolons to separate instructions.
Use `first | script | script` to try complete alternatives. Give `apply` and
`exact` one local or fully qualified name. Targets must be fully determined
Lean types. Julia specializes frequently used instruction sequences with
a generated function. Identifiers stay runtime data.

`synthesize` runs the same Julia search as `infer_instance`. Lean supplies the
candidate index, primitive goal operations and unification. Julia searches in
priority order, backtracks over premises and prunes active cycles. Search is
bounded to 512 candidate attempts. This is incomplete for general instance
problems, including cases that need tabling or delayed output parameters.
The result is a checked declaration for proof use. No executable code is
generated for the dictionary. These APIs do not intercept arbitrary
`.lean` files, macros or the official elaborator's internal typeclass calls.

### Incremental editing

```julia
session = Lean.Session(base; capacity = 4)
v1 = Lean.update!(session, "Work.lean", "def n := 41\n#eval n")
v2 = Lean.update!(session, "Work.lean", "def n := 41\n#eval n + 1")
Lean.profile(session)
empty!(session)
```

Each update supplies the whole document body. The filename identifies an
independent document, with all documents starting from the same base. Lean's
incremental frontend decides which commands can be reused. Unchanged commands
may skip side effects. Use `Lean.elaborate(base, source)` for fresh execution.
Failed edits leave the last successful revision available.

The session uses measured execution time and recent edit frequency to decide
which documents to retain. Capacity bounds the number of cached documents.
Snapshots held by Julia variables can outlive cache eviction. `Lean.profile`
reports successful revisions, failures, warm starts, evictions, total time in
successful calls (nanoseconds) and the retained filenames. A warm start means
that Lean received a previous snapshot, even if it had to reprocess every command.

Run the following commands in the Lean.jl repository with the toolchain selected:

```sh
julia --startup-file=no --threads=4 --project=. test/frontend.jl
julia --startup-file=no --project=. bench/frontend.jl
```

The benchmark checks the result of each edit and compares nine timed revisions
after one warm-up per path. It measures the latency of changing a definition
after 25 proofs. It excludes project building and reports resident environment
setup separately. `Lean.build` still delegates project builds to Lake.

## Single-thread benchmarks

Both checkers verified the same complete Mathlib export in fresh processes
pinned to one ARM64 core. Lean.jl used `-O3 --min-optlevel=3 --inline=yes`
and a prebuilt package image. nano-lean 0.4.6 was built with profile-guided
optimization and ran with its cache disabled.

| Checker | Lean.jl revision | Julia | Retired user-space instructions |
| --- | --- | --- | ---: |
| Lean.jl | `b81b9a7c8c` | 1.14.0-beta2 | 306,994,215,903 |
| nano-lean 0.4.6 (paired run) | `b81b9a7c8c` | — | 338,324,182,509 |
| Lean.jl | `b81b9a7c8c` | 1.13.4 | 318,529,163,227 |

In the Julia 1.14.0-beta2 comparison, Lean.jl retired 9.26% fewer instructions
than nano-lean. The separate Julia 1.13.4 run remains above the 310 billion
instruction target.

## JuliaLean verification

Lean.jl `f31df18158` checked the complete 4.95 GB JuliaLean `julia-base` export
(Lean 4.34.1) in 47 min 59 s on one thread. Revision `a1d516be5e` passed seven
reduced JuliaLean exports; it has not been tested on the full JuliaLean export.
