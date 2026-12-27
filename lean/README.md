# Lean 4 proof of Theorem 2.1 and Corollary 2.3

This directory is a Lean 4 package, `SlabHeat3D`, that proves the two main results of the paper [Fourier's law on growing time intervals in a three-dimensional anharmonic crystal](../papers/three_dimensional_fourier/Fourier_Law_and_Contact_Resistance_in_a_Three_Dimensional_Crystal.pdf):

- `SlabHeat3D.main_theorem` is Theorem 2.1,
- `SlabHeat3D.measurement_corollary` is Corollary 2.3,

both in [`SlabHeat3D/MainTheorem.lean`](SlabHeat3D/MainTheorem.lean). They carry no hypotheses beyond those of the paper and depend only on the axioms `propext`, `Classical.choice` and `Quot.sound`. Section 8 of the paper describes the formalization and lists what it does not cover.

## Checking the proof

Requirements: [elan](https://github.com/leanprover/elan). The toolchain (`leanprover/lean4:v4.29.0`) is pinned in [`lean-toolchain`](lean-toolchain); mathlib (commit `8a17838`) and the Brownian-motion library of R. Degenne (commit `d21d932`) are pinned in [`lakefile.toml`](lakefile.toml).

```bash
lake exe cache get                         # precompiled mathlib
lake build SlabHeat3D.MainTheorem          # the two endpoints and everything they import
lake env lean AuditUnion.lean              # axiom check of all 13,305 audited declarations
lake env lean PhysicalStatementChecks.lean # the results restated in the paper's notation
```

`AuditUnion.lean` fails unless every declaration listed in [`Audit.lean`](Audit.lean) exists, is listed once, and depends on no axiom other than the three above. `Audit.lean` itself prints the axioms of each declaration separately.

## Reading the statements

To check that `main_theorem` says what Theorem 2.1 says, read it in `MainTheorem.lean`, then [`PhysicalStatementChecks.lean`](PhysicalStatementChecks.lean), which restates it with the paper's normalizations spelled out, and then these definitions:

| Object in the paper | Lean name | File |
|---|---|---|
| Gibbs law with independent Brownian motions on the faces | `preparedLaw` | [`BathNoise.lean`](SlabHeat3D/BathNoise.lean) |
| The dynamics of Section 2 at bias $d$ | `microPath` | [`FaceHeat.lean`](SlabHeat3D/FaceHeat.lean) |
| Oriented Stratonovich bath heat $Q$ | `recordQ` | [`FaceHeat.lean`](SlabHeat3D/FaceHeat.lean) |
| Section records, area normalization | `planeHeat`, `meanPhysicalHeat`, `meanPlaneHeat`, `area` | [`PlaneHeatBalance.lean`](SlabHeat3D/PlaneHeatBalance.lean), [`PhysicalHeatResponse.lean`](SlabHeat3D/PhysicalHeatResponse.lean), [`UniformPlaneResponse.lean`](SlabHeat3D/UniformPlaneResponse.lean), [`Slab.lean`](SlabHeat3D/Slab.lean) |
| Hamiltonian, potential | `hamiltonian`, `potential` | [`Slab.lean`](SlabHeat3D/Slab.lean) |
| Collision operator $\mathsf A$ of (19) | `realCollision` | [`M6Collision.lean`](SlabHeat3D/M6Collision.lean) |
| Face weight $w$ of (20) | `slabWeight` | [`M6Graph.lean`](SlabHeat3D/M6Graph.lean) |
| $G_\ell(0)$, infimum of the zero-width form (22) | `zeroWidth` | [`M7Zero.lean`](SlabHeat3D/M7Zero.lean) |
| $K=\langle v,\mathsf A_-^{-1}v\rangle$ | `oddConductivity` | [`M7Cell.lean`](SlabHeat3D/M7Cell.lean) |

## Where each step of the paper is proved

```mermaid
flowchart LR
    BN["BathNoise, FaceHeat<br/>model"] --> PH["PhysicalHeatResponse<br/>Lemma 3.1"]
    BN --> UP["UniformPlaneResponse<br/>Prop. 3.2"]
    BN --> CR["Crossing233<br/>Appendix A"]
    CR --> M6["M6Bridge, M6Width, M6Width259<br/>Prop. 4.2"]
    KC["CollisionPSD, NullSpan,<br/>RegularResonance, M7*<br/>Section 5"] --> M6
    BN --> M4["M4WeakFinal<br/>Prop. 4.1"]
    PH --> TS["TwoSlotRecord<br/>record identity, Section 4"]
    UP --> TS
    M4 --> MT["MainTheorem<br/>Theorem 2.1, Corollary 2.3"]
    M6 --> MT
    KC --> MT
    TS --> MT
```

| Paper | Main Lean results | Files |
|---|---|---|
| Lemma 3.1 (finite-record identity) | `physical_net_heat_response`, `physical_heat_correlation_derivative` | `PhysicalHeatResponse.lean` |
| Proposition 3.2 (storage at any plane) | `physical_uniform_plane_storage` | `UniformPlaneResponse.lean` |
| Crossing response (17), Appendix A | `r25_233` | `Crossing233.lean` and the files it imports |
| Proposition 4.2 (positive widths) | `physical_width_bridge`, `width_kinetic_limit`, `m6_r27_259`, `primal_minimum` | `M6Bridge.lean`, `M6Width.lean`, `M6Width259.lean`, `M6Primal.lean` |
| Proposition 5.1 (collision form) | `bare_collision_form_nonneg`, `collision_null_eq`, `collision_gap`, `regular_resonance_limit` | `CollisionPSD.lean`, `NullSpan.lean`, `RegularResonance.lean` |
| Odd gap and $0<K<\infty$ | `real_odd_gap`, `odd_conductivity_pos`, `odd_conductivity_lift` | `M7Gap.lean`, `M7Cell.lean` |
| $G_\ell(0)$: positivity, continuity at zero width, minimizer, $\ell G_\ell\to K$ | `zero_width_pos`, `slab_width_continuous`, `m7_kinetic_zero_width`, `m7_zero_unique_minimizer`, `m7_intercept_eq`, `m7_r27_261_resistance`, `m7_r27_262` | `M7Zero.lean`, `M7Unique.lean`, `M7Assembly.lean`, `M7Thick.lean` |
| Proposition 4.1 (growing-degree estimate) | `weakEstimate_of_pos`, `estimate_p` | `M4WeakFinal.lean` and the `M4*` files it imports |
| Lemma H.10 (two-leg readings) | `twoA_unif` | `M4SelSeq.lean` |
| Lemma I.3 (directional transport) | `band_absorb`, `leg_lift`, `dir_transport_ten` | `M4DirAbsorb.lean`, `M4DirTensor.lean`, `M4DirTransTen.lean` |
| Record identity (twoslot) and the observation limit | `physical_observation_limit` | `TwoSlotRecord.lean` |
| Theorem 2.1, Corollary 2.3 | `main_theorem`, `measurement_corollary` | `MainTheorem.lean` |

All files are in [`SlabHeat3D/`](SlabHeat3D/); [`SlabHeat3D.lean`](SlabHeat3D.lean) imports every module. Files whose names begin with `M4`, `M6` or `M7` were written for the last stages of the proof (Proposition 4.1, Proposition 4.2 and the slab coefficient); the other files are named after what they prove. [`SlabHeat3D/Bonded/`](SlabHeat3D/Bonded/) repeats the Gibbs and gradient estimates for a slab whose normal bonds have variable strength; it serves the long-column comparison in Appendix G of the paper (`le:st-symbol`).

## Size

`MainTheorem.lean` imports, directly or indirectly, about 4,000 modules with about 3.8 × 10⁵ lines, counting blank and comment lines. Most of them serve Proposition 4.1. The chart below shows how much of the package each step needs; it is drawn by [`docs/figures/make_figures.py`](../docs/figures/make_figures.py) from the import graph.

<p align="center"><img src="../docs/figures/lean_closure.svg" alt="Lean files imported by each step's final theorem" width="820"></p>

## Other files

- [`FaceTemperatureChecks.lean`](FaceTemperatureChecks.lean): regression checks of the bath coupling at an individual face.
- The planning notes written during the formalization (in Chinese) are archived in [`../research/lean-notes/`](../research/lean-notes/). They are not needed to build or read the proof.
