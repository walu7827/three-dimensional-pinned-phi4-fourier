# Fourier’s law on growing time intervals in a three-dimensional anharmonic crystal

[Paper (PDF)](Fourier_Law_and_Contact_Resistance_in_a_Three_Dimensional_Crystal.pdf) · [LaTeX source](main.tex) · [Index of results](RESULTS.md) · [Lean development](../../lean/README.md) · [Project overview](../../README.md)

## What the paper proves

The model is a three-dimensional pinned φ⁴ lattice. The bulk follows Hamilton's equations, and only the two end faces are coupled to Langevin reservoirs. Starting from the Gibbs state, on each finite slab and for each finite observation time, differentiate in the temperature difference $d$ at $d=0$. Let $n$ be the number of bonds in the normal direction and $M^2$ the cross-section, with $M\asymp n$. Take $t_n=n\log n$, choose any plane $j_n$, and let $Y_{j_n}$ be the heat that has crossed it. Corollary 2.3 gives

$$
\lim_{\ell\to\infty}\lim_{n\to\infty,\ n\varepsilon^2\to\ell}
\frac{\varepsilon^2 n}{M^2 t_n}
\left.\partial_d\mathbb E_d Y_{j_n}(t_n)\right|_{d=0}
= K = \langle v,\mathsf A_-^{-1}v\rangle\in(0,\infty).
$$

Replacing the derivative by half the equilibrium second moment of the same heat, or the plane record by the net heat exchanged with the two baths, gives the same limit. Theorem 2.1 is the uniform statement: $t=ns$ with $s\to\infty$ and $s\le\exp((\log n)^\beta)$, for any fixed $0<\beta<1/11$.

**Within this linear-response setting and this order of limits the proof is unconditional.** The gain and loss terms of the four-phonon collisions and the reflection at the faces are determined by the model. The proof does not assume that the microscopic current obeys a transport equation, and it does not require a mixing time that is uniform in the size. A kinetic limit at fixed kinetic time does not by itself reach $t=n\log n$. The approximate solution of the Poisson equation is inserted on both sides of the time integral, so the error that accumulates with the observation time is quadratic in the residual.

Theorem 2.2 separates the bulk scattering from the two faces: $G_\ell^{-1}=\ell/K+R_\infty-\Xi/\ell+O(\ell^{-2})$. The contact term $R_\infty$ is strictly positive, and the adjustment of the phonon-number current gives $\Xi\ge0$. Whether $\Xi>0$ for the original dispersion is not decided. With the same faces, $G_\ell$ at any positive thickness is strictly below the collisionless conductance $C_f$, and at $\ell=K/C_f$ it is at most $C_f/2$.

## Where each step is proved

| Step | Location in the paper |
|---|---|
| Crossing response | [Appendix A](sections/crossing.tex) |
| Positive widths | [Proposition 4.2 and (18)](sections/microscopic.tex). The size limit is taken first; the kinetic width is then sent to zero. |
| Growing records | [Theorem 2.1 and Corollary 2.3](sections/model.tex), [equations (14)–(16)](sections/microscopic.tex) and [Appendix B](sections/technical.tex) |
| Thick-slab coefficient | [Section 5](sections/collision.tex) and [Section 6](sections/contact.tex): the collision form, the odd inverse moment, the contact resistance, the adjustment of the second current and the three-thickness test |
| Infinite time on each sample | [Section 7](sections/steady.tex) states the remaining signed integral. This question is open and is not part of the theorems. |

The results are limited to weak anharmonicity, comparable normal and transverse sizes and the stated iterated limit. No claim is made for the thermodynamic limit at fixed nonzero anharmonicity, for a temperature profile, or for Fourier's law when infinite time is taken on each slab first.

## Evidence and checks

The paper is self-contained: all lattice estimates are proved in its appendices. The proofs of Theorem 2.1 and Corollary 2.3 have been verified in Lean 4; Section 8 of the paper states exactly what is covered, and the [Lean README](../../lean/README.md) gives the commands. Of Theorem 2.2, only the two-sided bound on the resistance used in Theorem 2.1 is formalized; its monotonicity, the contact lower bound and the expansions are proved on paper. The paper cites commit `3d7718b46b2ac4d6f0b7133fb6e897740604a941` of this repository for the Lean development, `check_contact.py` and the figure scripts. Release v1.0.0, with the same Lean development and this paper, is archived on Zenodo: [doi:10.5281/zenodo.25676577](https://doi.org/10.5281/zenodo.25676577). `Slab_Technical_Derivations.zip` is an archive of earlier working notes; the paper does not rely on it.

Run **python3 build.py** in this directory to compile the paper and update the [build manifest](BUILD_MANIFEST.json). Tectonic, or latexmk with pdfLaTeX and BibTeX, can be used. The build checks cross-references, citations, missing glyphs and overfull boxes.

Run **python3 check_contact.py** (NumPy) to compare two independent finite-dimensional computations of the contact formula. Six synthetic spaces with 39 thicknesses each give a largest absolute difference of $2.94\times10^{-13}$ in the excess resistance. The check uses no data of the actual lattice and is not part of any proof.

The scripts in [`figures/`](figures/) draw Figures 4–6 of the paper (Python 3, NumPy, Matplotlib); [`figures/README.md`](figures/README.md) says what each computes.
