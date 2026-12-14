# Architecture Overview

## 1. Project Structure

Lean.jl is a single Julia module with a command-line kernel checker and an optional interface to Lean and Lake.

- [src/Lean.jl](src/Lean.jl) assembles the module; [src/](src/) contains import, kernel, and runtime implementations.
- [bin/check.jl](bin/check.jl) is the CLI entry point.
- [test/](test/) contains Julia tests and Lean/NDJSON regression fixtures.
- [bench/](bench/) contains Arena, comparison, profiling, and startup tools.
- [tools/](tools/) contains the separate formatting, style, and JETLS tooling project.
- [Project.toml](Project.toml), [flake.nix](flake.nix), and [flake.lock](flake.lock) specify the package and development environment; [.github/workflows/ci.yml](.github/workflows/ci.yml) defines CI.
- [README.md](README.md) covers usage and reported verification results; [AGENTS.md](AGENTS.md) records development and performance policies.

## 2. High-Level System Diagram

```mermaid
flowchart LR
    L[Lean leanexport] -->|NDJSON| I[File or IO stream]
    I --> P[Block reader and record parser]
    P --> E[In-memory export environment]
    P --> C[Declaration group checker]
    E <--> C
    C <--> K[Inference, evaluation, reduction and conversion]
    K <--> E
    C --> V[Count or verdict]
    V --> A[Julia API or CLI]
```

The checker consumes records in order and checks declaration groups as they arrive. Each check has a fresh environment; it does not invoke Lean to check the export.

## 3. Core Components

- **Import:** [ndjson.jl](src/ndjson.jl) reads buffered blocks and resolves export IDs; [fastrecords.jl](src/fastrecords.jl) handles compact records and [json_reader.jl](src/json_reader.jl) supports generic JSON decoding.
- **Kernel state:** [environment.jl](src/environment.jl), [names.jl](src/names.jl), [levels.jl](src/levels.jl), [values.jl](src/values.jl), and [tables.jl](src/tables.jl) represent syntax, universes, declarations, semantic values, and lookup tables.
- **Checking:** [check.jl](src/check.jl) drives groups; [declarations.jl](src/declarations.jl) checks declarations, with [inductive.jl](src/inductive.jl), [nested.jl](src/nested.jl), and [quotient.jl](src/quotient.jl) handling special groups. [infer.jl](src/infer.jl) implements type inference and checking.
- **Normalization and equality:** [evaluate.jl](src/evaluate.jl) evaluates terms, [reduce.jl](src/reduce.jl) reduces semantic expressions, and [convert.jl](src/convert.jl) checks definitional equality. [numerals.jl](src/numerals.jl) and [primitive_signatures.jl](src/primitive_signatures.jl) support guarded primitive reductions.

## 4. Data Stores

The per-check `ExportEnv` maps external IDs to compact internal IDs and holds names, universes, expression nodes,
checked declarations, and semantic state in memory. Input exports and test fixtures are ordinary files.

```mermaid
flowchart TD
    Next["Start declaration group"] --> Limit{"Retention limit exceeded?"}
    Limit -->|Yes| Reset["Clear durable semantic tables and recycle their values"]
    Limit -->|No| Kind{"Inductive or quotient?"}
    Reset --> Kind
    Kind -->|No| Ordinary["Check using durable semantic state"]
    Kind -->|Yes| Scratch["Check and install rules using isolated scratch state"]
    Scratch --> Discard["Recycle scratch tables and values"]
    Ordinary --> Continue["Continue with checked declarations and rules intact"]
    Discard --> Continue
    Continue -->|More groups| Next
```

The importer counts uses of an application as a function, saturating at two. Type inference can then stop at a shared prefix and reuse a judgment for the same scope and universe parameters. It checks every remaining argument. Saturated spine lengths stay iterative to bound recursion.

Constant heads, dependent Pi instantiations and recently inferred open applications use fixed-size tables. A lookup compares the full key. Inference also checks that the environments agree on the free variables and keeps checked and unchecked judgments separate. Collisions evict an entry and trigger recomputation. These tables are cleared with their value store before any handle is reused.

See [environment.jl](src/environment.jl) for the store layout and [declarations.jl](src/declarations.jl) for the group lifecycle.

## 5. External Integrations / APIs

[project.jl](src/project.jl) runs Lake in a child process with the project's working directory.
`Lean.build` delegates build planning and execution to Lake. Each `Lean.elaborate(project, source)` call runs
the official elaborator in a fresh process. `Lean.import_module` streams a built module's
`leanexport` output through the same checker as the file API and retains its `ExportEnv`.
It verifies that every requested declaration reached the checked table, since the exporter
can skip names and still exit successfully. `Lean.check(project, module_name, ...)` returns
only the count. See the [project examples](README.md#build-a-lean-project-from-julia).

- **Input:** Lean's `leanexport` produces NDJSON; the [README](README.md) specifies Lean 4.36.0 and format 3.1.0 for its quick start.
- **Julia API:** `Lean.check(path)` or `Lean.check(io)` returns the number of checked declaration groups. A supplied stream is read from its current position and left open. `Lean.Verdict` carries code `1` for rejection or `2` for unsupported cases or resource limits; see [check.jl](src/check.jl).
- **CLI:** `julia --project=. bin/check.jl [export.ndjson]` reads stdin when the path is omitted. Exit codes are `0` accepted, `1` rejected, `2` unsupported or resource-limited, and `3` internal error.
- **Lean Kernel Arena:** [bench/arena.jl](bench/arena.jl) checks Arena good/bad NDJSON cases against expected verdicts. The [Arena submission](https://github.com/leanprover/lean-kernel-arena/pull/430) is linked from the README.

### First build of a library

[`CheckBuild.lean`](native/CheckBuild.lean) runs outside the Julia process.
It asks Lake to resolve the selected libraries and their parsed import graph.
A worklist marks root-package modules that require executable code, propagating
the requirement through their dependencies even if a weaker edge was visited
first. For eligible modules it adds `compiler.postponeCompile` to Lake's setup
options and answers ordinary imports with Lake's public olean and its trace.
This avoids forcing the server's IR build on every import. Dependencies retain
their package settings. The mode reuses Lake's jobs, failure propagation and
trace invalidation. The driver collects exact artifact paths from completed
Lake jobs. It imports private parts so that proof bodies are available even
when the public interface exposes only a signature. One export per build
shares dependency tables across modules. A separate manifest holds exported
name IDs. Julia checks the stream and looks up each ID in its checked
declaration table before returning. Run `test/checkbuild.jl` for a mixed graph and a subsequent
regular build. See the [benchmark procedure](README.md#measure-first-build-cost).

### Embedded frontend

[The Julia loader](src/native.jl) asks Lake for the project search path and
toolchain. It checks the Lean revision before compiling and loading the
[Lean adapter](native/JuliaLean.lean) and [C shim](native/bridge.c).
The shim serializes synchronous requests on a native thread with a dedicated
stack. All reference-count operations on opaque Lean snapshots, including
releases from Julia finalizers, run there. Julia owns the returned output buffers.

[Environment](src/frontend.jl) shares one imported command state across
immutable branches. The adapter collects Lean diagnostics and uses
`Lean.Elab.IO.processCommandsIncrementally` for elaboration. It lazily indexes
imported recursors once and adds each branch's local recursors when exporting
a selection. The Julia checker always receives a fresh, complete dependency
closure and verifies the presence of each requested root.

Each embedded run and edit checks the safe additions to its document base
before handing the new environment to the caller. This can repeat verification
of declarations in a reused prefix. Kernel verdicts are never reused.

[Julia tactics](src/tactics.jl) operate on persistent Lean goal snapshots.
The adapter retains the core and metavariable contexts, so a failed branch
cannot mutate its parent. [Instance search](src/instances.jl) uses a bounded
depth-first traversal with live choice points across siblings. The native
adapter matches one rule at a time. The final closed term must pass Lean's
declaration check and the independent Julia kernel. On the third execution
of an opcode shape the Julia compiler specializes a straight-line method.
The cache admits at most 128 shapes of at most 32 instructions each. The
interpreter handles longer or uncached programs. User text never enters the
generated syntax tree.

[Session](src/session.jl) offers the last successful snapshot for a given
document to Lean. Every successful revision multiplies existing scores by
0.75 and credits the edited document with its peak observed latency. A full
cache admits a new document if its score reaches the lowest retained score.
This lets infrequent entries age out and preserves the measured cost of an
expensive document even when its recent incremental edits are cheap.
These scores affect retention only. Neither proof acceptance nor Julia
kernel evaluation depends on the profile.

## 6. Deployment & Infrastructure

The package and CLI run locally under Julia; there is no hosted deployment defined here. [flake.nix](flake.nix) supplies a development shell with Julia 1.14.0-beta2, elan, and perf for aarch64 and x86-64 Linux. [GitHub Actions](.github/workflows/ci.yml) runs tests on Julia 1.12.6 and, in the Nix shell, checks formatting and runs package tests. The CLI writes errors to standard error; benchmarking and profiling utilities are in [bench/](bench/).

## 7. Security Considerations

Use the project API only with trusted projects and source strings. Lake configuration,
dependencies and Lean commands can run code with the user's privileges. Checking an
existing NDJSON file or stream never starts Lake.

The embedded frontend loads native code into Julia. Lean initializers can keep
global references into imported modules, so the runtime and base import graph
stay live for the process lifetime. The project directory determines module
resolution. IO in embedded snippets uses Julia's process working directory.

The export is input to a checker, not proof of its own validity: parsing, declaration checking, inference, conversion, reduction, and the Julia runtime form part of the trust boundary. Unsafe or partial declarations are not checked; safe declarations referring to them are rejected, and otherwise the export is declined. Resource limits can also produce a decline, not acceptance. Some optimized numeral reductions are enabled only when checked definitions and dependencies match accepted fingerprints in [primitive_signatures.toml](src/primitive_signatures.toml). A successful check establishes the checker's verdict for the supplied export, not authentication of its origin.

## 8. Development & Testing Environment

Run `julia --startup-file=no --project=. test/lake.jl` with Lean 4.36.0 to exercise
both TOML and Lean DSL projects. Run `test/frontend.jl` separately in a fresh Julia
process for the native interface. See [the embedded examples](README.md#keep-lean-running-inside-julia)
for requirements. Both suites are separate from the Julia-only package tests.

Julia 1.12.6 or later is required. See the [quick start](README.md#quick-start) for entering `nix develop`, generating an export, and running the checker. Focused tests and fixtures are in [test/](test/); run package tests with `julia --project=. -e 'using Pkg; Pkg.test()'`. CI also runs `julia --startup-file=no --project=. test/runtests.jl` on the minimum Julia version. The separate [tools project](tools/Project.toml) provides Runic and JETLS. Run `julia --startup-file=no --project=tools tools/format.jl` to format Julia files in place and check the style rules. CI runs `julia --startup-file=no --project=tools tools/format.jl --check` after instantiation. See [AGENTS.md](AGENTS.md) for style and diagnostic policies.

## 9. Future Considerations / Roadmap

The outstanding performance target is to check the complete Mathlib export on Julia 1.13 within 310 billion retired user-space instructions. Full-export comparisons require controlled, single-threaded measurements; see the performance policy in [AGENTS.md](AGENTS.md).

## 10. Project Identification

- **Project:** Lean.jl
- **Repository:** [tani/Lean.jl](https://github.com/tani/Lean.jl)
- **Last updated:** 2026-12-13

## 11. Glossary / Acronyms

- **NDJSON:** Newline-delimited JSON, the record format consumed from `leanexport`.
- **Declaration group:** An exported unit checked and counted by `Lean.check`; it may contain related declarations.
- **Normalization by evaluation:** Evaluation into semantic values used to decide equality of Lean terms.
- **Definitional equality / conversion:** Kernel equality after applicable computation and unfolding, used in type checking.
- **Scratch:** Short-lived storage isolated for checking inductive or quotient groups.
- **Arena:** Lean Kernel Arena, a collection of checker cases and evaluation infrastructure.
