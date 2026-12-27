# Fourier's law in a three-dimensional anharmonic crystal

This repository contains a paper and its Lean 4 proof. The paper derives Fourier's law, in linear response and in a weak-coupling limit, for a three-dimensional crystal whose bulk dynamics is Hamiltonian. The proofs of the main theorem and of its corollary have been checked in Lean 4, with no axioms beyond the three standard ones of Lean's logic.

- **Paper:** [Fourier's law on growing time intervals in a three-dimensional anharmonic crystal](papers/three_dimensional_fourier/Fourier_Law_and_Contact_Resistance_in_a_Three_Dimensional_Crystal.pdf) (PDF, 84 pages; [LaTeX source](papers/three_dimensional_fourier/))
- **Archive:** release v1.0.0 (paper and Lean proof) on Zenodo, [doi:10.5281/zenodo.25676577](https://doi.org/10.5281/zenodo.25676577)
- **Lean proof:** [`lean/`](lean/), endpoints `main_theorem` and `measurement_corollary` in [`lean/SlabHeat3D/MainTheorem.lean`](lean/SlabHeat3D/MainTheorem.lean)

## The model

<p align="center"><img src="docs/figures/slab.svg" alt="The slab: a cubic lattice with n bonds between two faces, periodic in the transverse directions. The left face is coupled to a Langevin bath at temperature 1 + d/2 and the right face to one at 1 − d/2. A plane Y_j in the bulk records the heat that crosses it." width="820"></p>

The crystal is the slab $\lbrace 0,\dots,n\rbrace\times(\mathbb Z/M\mathbb Z)^2$ with $M$ of order $n$. Each site carries a displacement $q_i$ and a momentum $p_i$, with Hamiltonian

$$
H=\sum_i\Big(\frac{p_i^2+q_i^2}{2}+\frac{\varepsilon q_i^4}{4}\Big)+\frac12\sum_{\lbrace i,j\rbrace}(q_i-q_j)^2 .
$$

The bulk follows Hamilton's equations and has no noise. Only the two end faces are coupled to Langevin reservoirs, at temperatures $1\pm d/2$. The system starts from the Gibbs state, and the quantity of interest is the heat that crosses a plane, or enters from the baths, up to time $t$, per unit area, differentiated in the temperature difference $d$ at $d=0$. All phonon scattering in the bulk comes from the quartic term.

## The result

<p align="center"><img src="docs/figures/limits.svg" alt="Time axis: one transit and the collision time are both of order n. The theorem covers times t = ns with a_n ≤ s ≤ exp((log n)^β), which contains n log n. Infinite time on each slab is open. The order of limits is d → 0, then n → ∞ with nε² → ℓ, then ℓ → ∞." width="820"></p>

**Theorem 2.1.** Let $n\to\infty$ with $M\asymp n$ and $n\varepsilon^2\to\ell\in(0,\infty)$. For any fixed $0<\beta<1/11$, the conductance per unit area converges to the same limit $G_\ell$ at every cross-section and at the baths. For any $a_n\to\infty$, the convergence is uniform over observation times $t=ns$ with $a_n\le s\le\exp((\log n)^\beta)$, and the equilibrium heat fluctuations have the same limit. Moreover $G_\ell>0$, and $\ell G_\ell\to K\in(0,\infty)$ as $\ell\to\infty$, where $K=\langle v,\mathsf A_-^{-1}v\rangle$ is computed from the four-phonon collision operator $\mathsf A$ and the normal group velocity $v$.

**Corollary 2.3.** At time $t_n=n\log n$, for any choice of planes $j_n$,

$$
\lim_{\ell\to\infty}\ \lim_{n\to\infty,\ n\varepsilon^2\to\ell}\ \frac{\varepsilon^2 n}{M^2t_n}\,\partial_d\mathbb E_d\,Y_{j_n}(t_n)\Big|_{d=0}=K .
$$

In words: over such times, and to leading order for thick slabs, the heat crossing any plane per unit area and unit temperature difference is inversely proportional to the thickness, with conductivity $K/\varepsilon^2$.

The proof assumes no closure of the correlation hierarchy and no approach to a stationary state that is uniform in the size. **Theorem 2.2**, proved on paper, adds the contact resistance: $G_\ell^{-1}=\ell/K+R_\infty-\Xi/\ell+O(\ell^{-2})$ with $R_\infty>0$ and $\Xi\ge0$.

**What is not claimed.** The result holds for weak anharmonicity and in the order of limits shown above. The paper does not treat the limit $t\to\infty$ on each finite slab (Section 7 states exactly where that argument stops), a fixed nonzero anharmonicity, or a temperature profile.

## How the proof is organized

```mermaid
flowchart LR
    M["Model and heat records<br/>Section 2"] --> R["Response and storage<br/>Lemma 3.1, Prop. 3.2"]
    M --> A["Crossing response<br/>Appendix A"]
    A --> W["Positive-width limit<br/>Prop. 4.2"]
    K["Collision operator, slab coefficient<br/>Section 5"] --> W
    M --> P["Growing-degree estimate<br/>Prop. 4.1, Appendices B–J"]
    R --> T["Theorem 2.1"]
    W --> T
    P --> T
    T --> C["Corollary 2.3<br/>(t = n log n)"]
    K --> X["Contact resistance<br/>Section 6, Theorem 2.2"]
    classDef lean fill:#dff0e0,stroke:#3a7d44,color:#1f2328;
    classDef paper fill:#eef1f4,stroke:#8c959f,color:#1f2328;
    class M,R,A,W,K,P,T,C lean;
    class X paper;
```

Green boxes are verified in Lean; the grey box is proved on paper only. Of Theorem 2.2, only the upper bound on $R(\ell)$ and $R(\ell)\ge0$, which Theorem 2.1 uses, are formalized.

The idea in one sentence: an approximate solution of the Poisson equation for the boundary current, built from a polynomial test of growing degree, is inserted on both sides of the time integral, so that by momentum reversal the error accumulated over the observation time is quadratic in the residual. A finite kinetic time alone does not reach $t=n\log n$. The paragraph *Guide to the proof* after Proposition 4.1 in the paper expands this.

## The Lean proof

<p align="center"><img src="docs/figures/lean_closure.svg" alt="Bar chart of the Lean files imported by each step's final theorem: about 13 thousand lines for the model, 223 thousand for the crossing response, 238 thousand for the kinetic limit, 365 thousand for the growing-degree estimate and 384 thousand for Theorem 2.1 and Corollary 2.3." width="820"></p>

The statements in Lean are about the original stochastic dynamics, not an abstract semigroup. [`lean/PhysicalStatementChecks.lean`](lean/PhysicalStatementChecks.lean) restates Theorem 2.1 and Corollary 2.3 in the notation of the paper. [`lean/AuditUnion.lean`](lean/AuditUnion.lean) checks that every listed declaration depends only on `propext`, `Classical.choice` and `Quot.sound`. Section 8 of the paper says exactly what is and is not formalized. [`lean/README.md`](lean/README.md) maps the paper's steps to Lean files.

To check the proof (Lean 4 v4.29.0 through `elan`; mathlib is fetched precompiled):

```bash
cd lean
lake exe cache get
lake build SlabHeat3D.MainTheorem
lake env lean AuditUnion.lean
lake env lean PhysicalStatementChecks.lean
```

## Repository layout

```text
papers/three_dimensional_fourier/   the paper: LaTeX source, PDF, build script, figure scripts (figures/), numerical check of Section 6
lean/                               the Lean 4 proof
  SlabHeat3D/MainTheorem.lean       Theorem 2.1 and Corollary 2.3
  SlabHeat3D/                       about 4,000 modules (see lean/README.md for where each step lives)
  PhysicalStatementChecks.lean      restatement of the results in the paper's notation
  Audit.lean, AuditUnion.lean       axiom audit of every declaration named in the paper
docs/figures/                       figures in this README and the script that draws them
research/                           archived working notes (in Chinese), not needed to read the paper or check the proof;
                                    left out of release archives
```

The figures are regenerated with `python3 docs/figures/make_figures.py` (standard library only).

## License and citation

The Lean code and the scripts are licensed under the [Apache License 2.0](LICENSE). The paper (text, figures and LaTeX source) is licensed under [CC BY 4.0](papers/three_dimensional_fourier/LICENSE.md). Citation metadata is in [`CITATION.cff`](CITATION.cff).

## Author

Wenyi Lu. See the paper's acknowledgements for assistance received.
