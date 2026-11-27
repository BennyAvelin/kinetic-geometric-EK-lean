# A geometric Eyring–Kramers formula for kinetic Langevin operators: Lean formalization

[![Build and axiom audit](https://github.com/BennyAvelin/kinetic-geometric-EK-lean/actions/workflows/build.yml/badge.svg)](https://github.com/BennyAvelin/kinetic-geometric-EK-lean/actions/workflows/build.yml)
[![Comparator](https://github.com/BennyAvelin/kinetic-geometric-EK-lean/actions/workflows/comparator.yml/badge.svg)](https://github.com/BennyAvelin/kinetic-geometric-EK-lean/actions/workflows/comparator.yml)

This repository contains a Lean 4 formalization, built on Mathlib and Tau Ceti, of the main results
of

> Benny Avelin and Marçal Font i Elias, *A geometric Eyring–Kramers formula for kinetic Langevin
> operators with Lipschitz potentials*.

The manuscript source is included in [`manuscript/`](manuscript/); see
[`manuscript/SOURCE.md`](manuscript/SOURCE.md) for the snapshot and its SHA-256 hashes.

## What is formalized

The paper studies the mean hitting time of the kinetic Langevin equation
`dQ = P dt`, `dP = −(∇U(Q) + γP) dt + √(2γε) dW` for a locally Lipschitz double-well potential `U`
with at least quadratic growth. The mean hitting time `T_ε` of a terminal set `B` near the second
minimum is defined analytically, through penalized Cauchy problems. The main theorems give its
asymptotics as `ε → 0` in terms of a geometric capacity, in two cases: a cusp-shaped
(subquadratic) saddle and a quadratic or flatter (diffusive) saddle.

| Manuscript | Lean name | File |
|---|---|---|
| Theorem `thm:ek-cusp` (cusp case), formula `eq:ek-cusp-time` | `GKEK.ek_cusp` | [`GeometricKineticEK/Frozen/Thm/ek_cusp.lean`](GeometricKineticEK/Frozen/Thm/ek_cusp.lean) |
| Theorem `thm:ek-diffusive` (diffusive case), formula `eq:ek-diffusive-time` | `GKEK.ek_diffusive` | [`GeometricKineticEK/Frozen/Thm/ek_diffusive.lean`](GeometricKineticEK/Frozen/Thm/ek_diffusive.lean) |
| Lemma `ca:lem:pde-kinetic-evolution`, existence part, for the penalized problem `eq:ek-killed-evolution` | `GKEK.penalized_exists` | [`GeometricKineticEK/Frozen/Thm/penalized_exists.lean`](GeometricKineticEK/Frozen/Thm/penalized_exists.lean) |

The theorems are stated in terms of 35 frozen definitions in
[`GeometricKineticEK/Frozen/Defs/`](GeometricKineticEK/Frozen/Defs/), one per file, which transcribe
the objects of the manuscript. The main ones are:

| Manuscript | Lean definition |
|---|---|
| standing assumptions: `U ∈ W^{1,∞}_loc`, `eq:confinement`, exactly two local minima | `GKEK.Standing` |
| Hamiltonian and Gibbs measure, `eq:gibbs` | `GKEK.ham`, `GKEK.gibbs` |
| formal adjoint `ℒ*_ε`, `eq:adjoint` | `GKEK.adjOp` |
| solutions of the penalized problem `eq:ek-killed-evolution` | `GKEK.IsPenalizedSolution` |
| mean hitting time `T_ε`, `eq:ek-t-selection` | `GKEK.Raw.hitTime` |
| communication height and admissible levels, `eq:communication-height` | `GKEK.Raw.commHeight`, `GKEK.IsLevel` |
| tilted ellipsoids `A`, `B`, `eq:terminals` | `GKEK.tiltedEllipsoid`, `GKEK.IsTerminal` |
| cusp saddle, Assumptions `sh:ass:geometry`, `sh:ass:separation`, `sh:ass:force` | `GKEK.CuspSaddle` |
| diffusive saddle, `eq:ek-chart` and Assumptions `ass:ek-profiles`, `ass:ek-global`, `ass:ek-defect` | `GKEK.DiffusiveSaddle` |
| geometric capacity at a cusp saddle, `sh:eq:geometric-capacity` | `GKEK.capCusp` |
| geometric capacity at a diffusive saddle, `eq:geometric-capacity` | `GKEK.capDiff` |
| numerator `(2πε)^{d/2} ∫_{B(q_a,r)} e^{−U/ε} dq` | `GKEK.wellMass` |

The module docstring of each frozen file cites its source in the manuscript, by label and line
number where there is one. The file
[`formalization/declarations.json`](formalization/declarations.json) lists every frozen definition
and theorem with its module, its source label and line, and the SHA-256 of its file and of its
declaration text.

### The main theorems

The statements below are copied verbatim from the files in the table above. They live in
namespace `GKEK`, after `open MeasureTheory Filter Topology Set Asymptotics`,
`open scoped ENNReal NNReal Laplacian` and, for the two Eyring–Kramers theorems, `open GKEK.Raw`.

**Cusp case** (`thm:ek-cusp`):

```lean
theorem ek_cusp (d : ℕ) (hd0 : 0 < d) (hd : Module.finrank ℝ (Pos d) = (d - 1) + 1)
    (U : Pos d → ℝ) (qa qb : Pos d) (hU : Standing U qa qb) (B : Set (Phase d)) :
    ∃ V₀ ∈ 𝓝 (Phase.mk qa 0), ∀ lam : ℝ, IsLevel U qa qb lam → IsTerminal U lam qb B → ∀ γ > 0, CuspSaddle hd U qa qb →
      ∀ A ⊆ V₀, IsTerminal U lam qa A →
      ∀ w : ℝ → ℝ → ℝ → Phase d → ℝ,
        (∀ ε > 0, ∀ k > 0, IsPenalizedSolution U γ ε B k (w ε k)) →
        (∀ᶠ ε in 𝓝[>] (0 : ℝ), hitTime (w ε) (Phase.mk qa 0) < ∞) ∧
        (∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < capCusp hd U A B ε ∧ capCusp hd U A B ε < ∞) ∧
        ∀ᶠ r in 𝓝[>] (0 : ℝ),
          (fun ε => (hitTime (w ε) (Phase.mk qa 0)).toReal) ~[𝓝[>] (0 : ℝ)]
            fun ε => wellMass U qa r ε / (capCusp hd U A B ε).toReal
```

**Diffusive case** (`thm:ek-diffusive`):

```lean
theorem ek_diffusive (d : ℕ) (hd0 : 0 < d) (hd : Module.finrank ℝ (Phase d) = (2 * d - 1) + 1)
    (U : Pos d → ℝ) (qa qb : Pos d) (hU : Standing U qa qb) (B : Set (Phase d)) :
    ∃ V₀ ∈ 𝓝 (Phase.mk qa 0), ∀ lam : ℝ, IsLevel U qa qb lam → IsTerminal U lam qb B → ∀ γ > 0,
      ∀ (z n : Phase d) (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] Phase d)
        (P : Chart (2 * d - 1) ≃L[ℝ] Phase d) (Hs a rs : ℝ)
        (IY : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1)))),
      DiffusiveSaddle hd U γ qa qb z n E P Hs a rs IY →
      Disjoint B (closure ((fun c => z + P c) '' (WithLp.toLp 2 '' (IY.1 ×ˢ IY.2)))) →
      (∀ x ∈ B, ham U x ≤ Hs - rs) →
      ∀ A ⊆ V₀, IsTerminal U lam qa A →
      Disjoint A (closure ((fun c => z + P c) '' (WithLp.toLp 2 '' (IY.1 ×ˢ IY.2)))) →
      (∀ x ∈ A, ham U x ≤ Hs - rs) →
      ∀ w : ℝ → ℝ → ℝ → Phase d → ℝ,
        (∀ ε > 0, ∀ k > 0, IsPenalizedSolution U γ ε B k (w ε k)) →
        (∀ᶠ ε in 𝓝[>] (0 : ℝ), hitTime (w ε) (Phase.mk qa 0) < ∞) ∧
        (∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < capDiff hd U P Hs a A B ε ∧ capDiff hd U P Hs a A B ε < ∞) ∧
        ∀ᶠ r in 𝓝[>] (0 : ℝ),
          (fun ε => (hitTime (w ε) (Phase.mk qa 0)).toReal) ~[𝓝[>] (0 : ℝ)]
            fun ε => wellMass U qa r ε / (capDiff hd U P Hs a A B ε).toReal
```

**Existence of penalized solutions** (existence part of `ca:lem:pde-kinetic-evolution`). It shows
that the hypothesis on the family `w` in the two theorems above can be met:

```lean
theorem penalized_exists (d : ℕ) (hd0 : 0 < d) (γ : ℝ) (hγ : 0 < γ) (U : Pos d → ℝ)
    (hlip : LocallyLipschitz U) (hnn : ∀ q, 0 ≤ U q)
    (hcoer : ∃ c > 0, ∃ C : ℝ, ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (B : Set (Phase d)) (hB : MeasurableSet B) :
    ∃ w : ℝ → ℝ → ℝ → Phase d → ℝ, ∀ ε > 0, ∀ k > 0, IsPenalizedSolution U γ ε B k (w ε k)
```

The quantifier order makes the neighbourhood `V₀` depend only on `U`, `q_a`, `q_b` and `B`, as the
manuscript says. Besides the asymptotic formula, both theorems conclude that the hitting time is
finite and the capacity positive and finite for all small `ε > 0`.

## Proof status

- The library contains no `sorry` and declares no axioms. The only `sorry`s in the repository are
  the three intentional ones in the comparator challenges in
  [`GeometricKineticEKAudit/Challenge/`](GeometricKineticEKAudit/Challenge/), which are not part of
  the library.
- Each of `GKEK.ek_cusp`, `GKEK.ek_diffusive` and `GKEK.penalized_exists` depends only on the
  axioms `propext`, `Classical.choice` and `Quot.sound`.
- Each anchor file in `GeometricKineticEK/Frozen/Thm/` proves its theorem by applying a provider
  theorem from `GeometricKineticEK/Frozen/Thm/Provider/`, which assembles the proof from
  `GeometricKineticEK/Helper/` and `GeometricKineticEK/Foundations/`.
- The results cited by the manuscript from the literature are not assumed: they are proved in Lean
  from Mathlib and Tau Ceti.

## Errata and deviations

[`docs/ERRATA-AND-DEVIATIONS.md`](docs/ERRATA-AND-DEVIATIONS.md) records every difference between
the Lean statements and the manuscript.

| Source | Errata | Deviations in the statements | Equivalent reformulations | Proof supplements and route |
|---|---|---|---|---|
| Manuscript | 0 | 6 | 12 | 8 |

The main points:

- No erratum of the manuscript was found.
- Several hypotheses are weaker than printed, so the theorems are stronger: the diffusive chart
  need not be oriented, the cusp modulus `ω` need not be continuous, and the penalized solutions
  need only be continuous for positive time rather than Hölder continuous.
- The theorems add the conclusions that the hitting time is finite and the capacity positive and
  finite for small `ε`.
- `GKEK.penalized_exists` states only existence, for the penalized problem with a Borel set `B`,
  but globally in time.

## Default values

Lean functions are total, so Mathlib gives operations such as `x / 0` or the integral of a
non-integrable function a default value. [`docs/DEFAULT-VALUES.md`](docs/DEFAULT-VALUES.md) lists
where the frozen definitions take such values and shows that the hypotheses of every main theorem
exclude them.

## Toolchain and dependencies

- Lean `leanprover/lean4:v4.36.0-rc2` (see [`lean-toolchain`](lean-toolchain)).
- [Mathlib](https://github.com/leanprover-community/mathlib4) at commit
  `048fffa1dbcd080d3058fab41d8c188168595c22`.
- [Tau Ceti](https://github.com/TauCetiProject/TauCeti) at commit
  `91942aa9ff8cea04d0d9905b80f75c07ce2379c4`.

Both are pinned in [`lakefile.toml`](lakefile.toml) and
[`lake-manifest.json`](lake-manifest.json). Mathlib is pinned to the commit that Tau Ceti's own
manifest uses. General results of analysis and measure theory, for example on Sobolev functions,
weak derivatives, mollification and Lebesgue spaces, come from Mathlib and Tau Ceti. Everything
specific to the paper, including the regularity theory for kinetic equations and the solution
theory of the Cauchy problem, is proved in this repository.

## Building

Install [elan](https://github.com/leanprover/elan), then run, from the repository root:

```sh
lake exe cache get   # download prebuilt Mathlib
lake build           # build the library (Tau Ceti and this project are built from source)
```

The first build compiles Tau Ceti and about 1200 project modules. It takes about 9 CPU-hours
(about 1 h on 24 cores; several hours on a laptop or CI runner).

### Axiom check

```sh
lake env lean GeometricKineticEKAudit/AxiomsAudit.lean
```

prints, for each of the three main theorems,

```
'GKEK.ek_cusp' depends on axioms: [propext, Classical.choice, Quot.sound]
```

and the same for `GKEK.ek_diffusive` and `GKEK.penalized_exists`.

### Comparator checks

Each main theorem also has a challenge for
[comparator](https://github.com/leanprover/comparator), run through `lake comparator`, which is
part of the pinned Lean toolchain:

| Configuration | Challenge | Solution |
|---|---|---|
| [`comparators/EkCusp.json`](comparators/EkCusp.json) | [`Challenge/EkCusp.lean`](GeometricKineticEKAudit/Challenge/EkCusp.lean) | [`Solution/EkCusp.lean`](GeometricKineticEKAudit/Solution/EkCusp.lean) |
| [`comparators/EkDiffusive.json`](comparators/EkDiffusive.json) | [`Challenge/EkDiffusive.lean`](GeometricKineticEKAudit/Challenge/EkDiffusive.lean) | [`Solution/EkDiffusive.lean`](GeometricKineticEKAudit/Solution/EkDiffusive.lean) |
| [`comparators/PenalizedExists.json`](comparators/PenalizedExists.json) | [`Challenge/PenalizedExists.lean`](GeometricKineticEKAudit/Challenge/PenalizedExists.lean) | [`Solution/PenalizedExists.lean`](GeometricKineticEKAudit/Solution/PenalizedExists.lean) |

- A **challenge** states the theorem, byte for byte as in its anchor file, with a single
  intentional `sorry`. It imports only Mathlib and exactly the frozen definition modules that the
  statement uses, so a reader can check the claim from the challenge and those definitions alone.
- The **solution** imports the anchor file, which proves the theorem from the library.
- The **configuration** names the theorem, permits only the axioms `propext`, `Classical.choice`
  and `Quot.sound`, and asks for an independent replay of the solution by the nanoda kernel
  (`nanoda_bin`, shipped with the Lean toolchain) in addition to Lean's own kernel.

Comparator builds and exports both modules in a `bwrap` sandbox and checks that the statement and
its whole dependency closure agree between challenge and solution, and that the proof uses only the
permitted axioms. It then replays the solution in the external kernels of the configuration
(nanoda) and, last, in Lean's own kernel (`leanchecker`). Install bubblewrap (on Debian or Ubuntu,
`sudo apt-get install bubblewrap`; on Ubuntu 24.04 unprivileged user namespaces must also be
allowed, see the comparator workflow), build the project, and run, one configuration at a time,

```sh
lake env lake comparator --config comparators/EkCusp.json
lake env lake comparator --config comparators/EkDiffusive.json
lake env lake comparator --config comparators/PenalizedExists.json
```

(`lake env` puts the toolchain's `nanoda_bin` on `PATH`). Each run ends with
`Your solution is okay!` on success.

**Resources.** The exported solution contains the whole Mathlib closure. The exporter needs about
9 GB of memory and the exports about 2 GB of disk; the nanoda replay needs up to about 2 GB of
memory and a few minutes. The replay in Lean's own kernel needs much more: well over 64 GB of
memory (see the results below), and it has not been run to completion. A machine with about
128 GB of RAM is recommended; run the configurations one at a time.

**Results (2026-11-27).** Run locally as above, one configuration at a time: for all three
configurations the statement match and the axiom check passed and nanoda accepted the solution
(nanoda took about 2.5 minutes for `EkCusp` and `EkDiffusive` and about 1.5 minutes for
`PenalizedExists`; the exporter peaked at about 9 GB and nanoda at about 2 GB). Nanoda is an
independent kernel; `leanchecker` re-checks the proofs with Lean's own kernel. A full replay with
`leanchecker` was not completed. `leanchecker --fresh GeometricKineticEK.Frozen.Thm.penalized_exists`,
for the smallest of the three theorems, was run on a 62 GB machine with a 128 GB swap file and a
30 GB RAM cap: it reached a peak of 66 GB (RAM plus swap) and was still growing when, after
4 h 37 min (1 h 42 min of CPU time), the system's memory-pressure daemon (systemd-oomd) stopped
it. That is not a verification result. A full `leanchecker` replay therefore needs well over 64 GB
of memory; a machine with about 128 GB of RAM is recommended. The independent nanoda kernel
accepts all three theorems, locally and in CI. See also the CI section.

### Continuous integration

[`build.yml`](.github/workflows/build.yml) builds the library and the audit library, runs the
axiom check for the three theorems and checks the metadata: the frozen files match their hashes in
`formalization/declarations.json`, every library file is a Lean module, no file outside the
challenges contains `sorry` or declares an axiom, each challenge states its theorem byte for byte
as in its anchor, and the statements quoted above are verbatim.
[`comparator.yml`](.github/workflows/comparator.yml) runs the three comparator checks: the
statement match, the axiom check and the nanoda replay. It does not run the replay in Lean's own
kernel, which needs more memory than a hosted runner has. A hosted runner for a private repository
has only about 7 GB of memory, less than the exporter needs, so on hosted runners the workflow
first adds an 8 GB swapfile; `build.yml` does the same, because two modules elaborate at once on
such a runner. A first run on an empty cache may not finish within the job limit. Its build then
stops at a deadline and its partial build is still saved to the cache, so the next run resumes
from it.

## Repository layout

| Path | Contents |
|---|---|
| `GeometricKineticEK/Frozen/Defs/` | the 35 frozen definitions |
| `GeometricKineticEK/Frozen/Thm/` | the three main theorems, and their providers in `Provider/` |
| `GeometricKineticEK/Foundations/`, `GeometricKineticEK/Helper/` | the proofs |
| `GeometricKineticEKAudit/` | comparator challenges and solutions, and the axiom check |
| `comparators/` | comparator configurations |
| `formalization/declarations.json` | the list of frozen declarations with their hashes and sources |
| `manuscript/` | the manuscript snapshot |
| `docs/` | the errata and deviations record and the default-values notes |

## License and citation

The Lean code is released under the Apache License 2.0; see [`LICENSE`](LICENSE). The manuscript
text and figures in [`manuscript/`](manuscript/) are © Benny Avelin and Marçal Font i Elias and
are licensed under the Creative Commons Attribution 4.0 International License (CC BY 4.0); see
[`manuscript/LICENSE`](manuscript/LICENSE). If you use this formalization, please cite it as
described in [`CITATION.cff`](CITATION.cff), together with the paper.

The dependencies [Mathlib](https://github.com/leanprover-community/mathlib4) and
[Tau Ceti](https://github.com/TauCetiProject/TauCeti) are licensed under the Apache License 2.0.
They are not redistributed in this repository: Lake fetches them at the pinned commits.
