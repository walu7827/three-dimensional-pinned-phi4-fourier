# Reusable results and citation guide

For the status of the microscopic Fourier law, see the [six-stage project overview](../../README.md#整体路线图). This index lists reusable results within those stages.

These locators refer to LaTeX labels so they survive renumbering.
All limits involving the physical crystal retain the order in Theorem 2.1.

| Result | Input and conclusion | Source |
|---|---|---|
| Uniform section transfer | Finite-range energy balance, Gibbs variance of weighted storage and the reversed heat martingale give \(O(\sqrt{(n+1)/t})\) for response and root second moments, uniform in the cut. | [Storage proposition, pr:store](sections/response.tex) |
| Growing-time measurement | At fixed kinetic thickness and $t=ns$ with $s\to\infty$, $s\le\exp((\log n)^\beta)$, $0<\beta<1/11$, all cuts and both bath and section variances give the same conductance. At $t=n\log n$ the subsequent thick limit gives conductivity $K$ after multiplication by $\varepsilon^2$. | [th:main, cor:measurement](sections/model.tex) |
| Residual on both sides | Momentum reversal and $B=\mathcal Kp+z$ give bath error $O(s^{-1}+\delta+s\delta^2)$ relative to the finite polynomial scalar when $\|z\|=O(\delta)$. For all sections add $O(s^{-1/2})$. Identification of the scalar has no asserted rate. | [eq:twoslot, eq:record, eq:budget](sections/microscopic.tex) |
| Crossing response | The adjoint Volterra test cancels the unknown quadratic response. True Gibbs degree estimates and the energy transfer remove the higher returns. The harmonic comparison retains stored energy. | [Appendix A, eq:combined to eq:vanish](sections/crossing.tex) |
| Positive-width identification | The polynomial gives an admittance error $O(\sqrt\lambda+\delta/\sqrt\lambda)$. In transit units shrinking widths with $\delta^2=o(\lambda)$ reach the same limit. | [pr:cross, eq:bridge](sections/microscopic.tex) |
| Finite construction | Use S42 (556) on the symmetry sector and the S99 construction (2460)–(2462). A weighted least-squares problem controls the unprojected residual. | [Appendix B, eq:stable and eq:weak](sections/technical.tex) |
| Current-constrained resistance | A bounded gapped parity-preserving collision operator with the two stated even invariants and \(w\asymp v^2\) admits the odd-field dual minimum at unit heat flux. Keep both invariant fluxes constant. | [le:dual](sections/contact.tex) |
| Exponential separation at prescribed currents | Subtract the least dissipative constant field. Its remainder has zero flux in both channels, so spatial cutoffs preserve admissibility. The one-face cost matrix converges exponentially. Identical contacts give the exact doubled half-interval formula. | [eq:half, eq:exact, le:exp](sections/contact.tex) |
| Number-current adjustment | Minimize the quadratic cost over the number flux. With the notation of Section 6, \(R(\ell)=R_\infty-4b^2/(\ell m+2d_c)+O(e^{-c\ell})\). A nonzero \(b\) is needed for an algebraic correction. | [eq:schur](sections/contact.tex) |
| Three-thickness test | For total resistance \(S\), \((4\ell/3)[3S(2\ell)-2S(\ell)-S(4\ell)]\to4b^2/m\). Needs errors \(o(1/\ell)\) in resistance. The sign of \(b\) cannot be inferred. | [eq:three](sections/contact.tex) |
| Exact steady discrepancy | With momentum reversal and the integrated semigroup on the specified polynomial inputs, the only order-one correction is minus the signed integrated residual correlation. Its vanishing across samples is open. | [eq:return](sections/steady.tex) |

The contact argument requires the boundedness and gap used to control the
cutoff cost. Applying it to an unbounded collision form requires a separate
domain estimate. The proof in this paper uses neither a numerical value for
the two-current pairing nor an assumed temperature jump.
