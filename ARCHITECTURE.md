# Architecture Overview

## 1. Project Structure

Lean.jl is a single Julia module and command-line checker, not a frontend, database-backed application, or network service.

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
- **Normalization and equality:** [evaluate.jl](src/evaluate.jl) evaluates terms, [reduce.jl](src/reduce.jl) reduces semantic expressions, [caseselect.jl](src/caseselect.jl) selects matcher branches without building the others, and [convert.jl](src/convert.jl) checks definitional equality. [numerals.jl](src/numerals.jl) and [primitive_signatures.jl](src/primitive_signatures.jl) support guarded primitive reductions.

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

- **Input:** Lean's `leanexport` produces NDJSON; the [README](README.md) specifies Lean 4.38.0-rc1 and format 3.2.0 for its quick start.
- **Julia API:** `Lean.check(path)` or `Lean.check(io)` returns the number of checked declaration groups. A supplied stream is read from its current position and left open. `Lean.Verdict` carries code `1` for rejection or `2` for unsupported cases or resource limits; see [check.jl](src/check.jl).
- **CLI:** `julia --project=. bin/check.jl [export.ndjson]` reads stdin when the path is omitted. Exit codes are `0` accepted, `1` rejected, `2` unsupported or resource-limited, and `3` internal error.
- **Lean Kernel Arena:** [bench/arena.jl](bench/arena.jl) checks Arena good/bad NDJSON cases against expected verdicts. The [Arena submission](https://github.com/leanprover/lean-kernel-arena/pull/430) is linked from the README.

## 6. Deployment & Infrastructure

The package and CLI run locally under Julia; there is no hosted deployment defined here. [flake.nix](flake.nix) supplies a development shell with Julia 1.14.0-rc1, elan, and perf for aarch64 and x86-64 Linux. [GitHub Actions](.github/workflows/ci.yml) runs tests on Julia 1.12.6 and, in the Nix shell, checks formatting and runs package tests. The CLI writes errors to standard error; benchmarking and profiling utilities are in [bench/](bench/).

## 7. Security Considerations

The export is input to a checker, not proof of its own validity: parsing, declaration checking, inference, conversion, reduction, and the Julia runtime form part of the trust boundary. Unsafe or partial declarations are not checked; safe declarations referring to them are rejected, and otherwise the export is declined. Resource limits can also produce a decline, not acceptance. Some optimized numeral reductions are enabled only when checked definitions and dependencies match accepted fingerprints in [primitive_signatures.toml](src/primitive_signatures.toml). A successful check establishes the checker's verdict for the supplied export, not authentication of its origin.

## 8. Development & Testing Environment

Julia 1.12.6 or later is required. See the [quick start](README.md#quick-start) for entering `nix develop`, generating an export, and running the checker. Focused tests and fixtures are in [test/](test/); run package tests with `julia --project=. -e 'using Pkg; Pkg.test()'`. CI also runs `julia --startup-file=no --project=. test/runtests.jl` on the minimum Julia version. The separate [tools project](tools/Project.toml) provides Runic and JETLS. Run `julia --startup-file=no --project=tools tools/format.jl` to format Julia files in place and check the style rules. CI runs `julia --startup-file=no --project=tools tools/format.jl --check` after instantiation. See [AGENTS.md](AGENTS.md) for style and diagnostic policies.

## 9. Future Considerations / Roadmap

The outstanding performance target is to check the complete Mathlib export on Julia 1.13 within 310 billion retired user-space instructions. Full-export comparisons require controlled, single-threaded measurements; see the performance policy in [AGENTS.md](AGENTS.md).

## 10. Project Identification

- **Project:** Lean.jl
- **Repository:** [tani/Lean.jl](https://github.com/tani/Lean.jl)
- **Last updated:** 2026-12-08

## 11. Glossary / Acronyms

- **NDJSON:** Newline-delimited JSON, the record format consumed from `leanexport`.
- **Declaration group:** An exported unit checked and counted by `Lean.check`; it may contain related declarations.
- **Normalization by evaluation:** Evaluation into semantic values used to decide equality of Lean terms.
- **Definitional equality / conversion:** Kernel equality after applicable computation and unfolding, used in type checking.
- **Scratch:** Short-lived storage isolated for checking inductive or quotient groups.
- **Arena:** Lean Kernel Arena, a collection of checker cases and evaluation infrastructure.
