import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# M4: the `M`-energy step of le:gr-V

Paper, growing.tex, proof of Lemma le:gr-V:

> Let `M=I-3ε∑_{a<b}D_{ab}`. […] so `I/2≤M≤2I` under the first condition.
> […] The real part of the zero- and first-order terms is `≤0` […] Hence
> the `M`-energy grows at most by the factor `exp(Cε²(j+1)^4t)`, which is
> bounded for `t≤h`. The adjoint is treated in the same way.

The step "hence" is the following energy (Gronwall) estimate, stated for a
general real inner product space: if `m₁‖v‖²≤⟨Mv,v⟩≤m₂‖v‖²` and
`⟨M𝖡v,v⟩≤κ⟨Mv,v⟩`, every solution of `u'=𝖡u` satisfies
`m₁‖u(t)‖²≤e^{2κt}m₂‖u(0)‖²`, and `‖e^{t𝖡}‖≤(m₂/m₁)^{1/2}e^{κt}`.
-/

namespace SlabHeat3D.FiniteMin
open ContinuousLinearMap

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
local notation "⟪" x ", " y "⟫" => @inner ℝ _ _ x y

/-- **The `M`-energy estimate.** -/
theorem energy_growth (Bg M : V →L[ℝ] V) (hM : ∀ v w,⟪M v, w⟫=⟪v, M w⟫) {κ : ℝ}
    (hB : ∀ v,⟪M (Bg v), v⟫ ≤ κ*⟪M v, v⟫) (u : ℝ → V) (hu : ∀ t,HasDerivAt u (Bg (u t)) t)
    {t : ℝ} (ht : 0 ≤ t) : ⟪M (u t), u t⟫ ≤ Real.exp (2*κ*t)*⟪M (u 0), u 0⟫ := by
  let E : ℝ → ℝ := fun s => ⟪M (u s), u s⟫
  have hE : ∀ s,HasDerivAt E (2*⟪M (Bg (u s)), u s⟫) s := by
    intro s
    have h1 : HasDerivAt (fun s => M (u s)) (M (Bg (u s))) s :=
      M.hasFDerivAt.comp_hasDerivAt s (hu s)
    have h := h1.inner ℝ (hu s)
    convert h using 1
    rw [hM (u s),real_inner_comm (u s)]; ring
  let g : ℝ → ℝ := fun s => Real.exp (-(2*κ*s))*E s
  have hg : ∀ s,HasDerivAt g (Real.exp (-(2*κ*s))*(2*⟪M (Bg (u s)), u s⟫-2*κ*E s)) s := by
    intro s
    have h0 : HasDerivAt (fun s => -(2*κ*s)) (-(2*κ)) s := by
      simpa using ((hasDerivAt_id s).const_mul (2*κ)).neg
    convert (h0.exp).mul (hE s) using 1; ring
  have anti : Antitone g := by
    refine antitone_of_deriv_nonpos (fun s => (hg s).differentiableAt) fun s => ?_
    rw [(hg s).deriv]
    refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le ?_
    have := hB (u s); simp only [E]; linarith
  have h := anti ht
  simp only [g,mul_zero,neg_zero,Real.exp_zero,one_mul] at h
  have e : Real.exp (2*κ*t)*Real.exp (-(2*κ*t))=1 := by rw [← Real.exp_add]; simp
  calc E t=Real.exp (2*κ*t)*(Real.exp (-(2*κ*t))*E t) := by rw [← mul_assoc,e,one_mul]
    _ ≤ Real.exp (2*κ*t)*E 0 := mul_le_mul_of_nonneg_left h (Real.exp_pos _).le

/-- **le:gr-V in norm form.** Under `m₁‖v‖²≤⟨Mv,v⟩≤m₂‖v‖²`, every solution of
`u'=𝖡u` has `m₁‖u(t)‖²≤m₂e^{2κt}‖u(0)‖²`. -/
theorem energy_norm_growth (Bg M : V →L[ℝ] V) (hM : ∀ v w,⟪M v, w⟫=⟪v, M w⟫) {κ m₁ m₂ : ℝ}
    (hlo : ∀ v,m₁*‖v‖^2 ≤ ⟪M v, v⟫) (hhi : ∀ v,⟪M v, v⟫ ≤ m₂*‖v‖^2)
    (hB : ∀ v,⟪M (Bg v), v⟫ ≤ κ*⟪M v, v⟫) (u : ℝ → V) (hu : ∀ t,HasDerivAt u (Bg (u t)) t)
    {t : ℝ} (ht : 0 ≤ t) : m₁*‖u t‖^2 ≤ m₂*Real.exp (2*κ*t)*‖u 0‖^2 := by
  have h := energy_growth Bg M hM hB u hu ht
  calc m₁*‖u t‖^2 ≤ ⟪M (u t), u t⟫ := hlo _
    _ ≤ Real.exp (2*κ*t)*⟪M (u 0), u 0⟫ := h
    _ ≤ Real.exp (2*κ*t)*(m₂*‖u 0‖^2) := mul_le_mul_of_nonneg_left (hhi _) (Real.exp_pos _).le
    _ = m₂*Real.exp (2*κ*t)*‖u 0‖^2 := by ring

/-- The propagator `V(t)=e^{t𝖡}` obeys the same bound:
`m₁‖e^{t𝖡}v‖²≤m₂e^{2κt}‖v‖²`. -/
theorem exp_energy_bound [CompleteSpace V] (Bg M : V →L[ℝ] V) (hM : ∀ v w,⟪M v, w⟫=⟪v, M w⟫)
    {κ m₁ m₂ : ℝ} (hlo : ∀ v,m₁*‖v‖^2 ≤ ⟪M v, v⟫) (hhi : ∀ v,⟪M v, v⟫ ≤ m₂*‖v‖^2)
    (hB : ∀ v,⟪M (Bg v), v⟫ ≤ κ*⟪M v, v⟫) (v : V) {t : ℝ} (ht : 0 ≤ t) :
    m₁*‖NormedSpace.exp (t • Bg) v‖^2 ≤ m₂*Real.exp (2*κ*t)*‖v‖^2 := by
  have hu : ∀ s,HasDerivAt (fun s : ℝ => NormedSpace.exp (s • Bg) v)
      (Bg (NormedSpace.exp (s • Bg) v)) s := by
    intro s
    have h := hasDerivAt_exp_smul_const' (𝕂:=ℝ) Bg s
    exact (ContinuousLinearMap.apply ℝ V v).hasFDerivAt.comp_hasDerivAt s h
  have h := energy_norm_growth Bg M hM hlo hhi hB _ hu ht
  simpa using h

end SlabHeat3D.FiniteMin
