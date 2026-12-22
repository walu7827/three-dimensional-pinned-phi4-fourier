import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Algebra.Module.Basic

/-!
# M4: the time pairing of le:gr-read (iv)

growing.tex, proof of le:gr-read (iv):
> Write the operator as `A(t)⊗B(t)` ... Put `A(t)` on the input and `B(t)^*`
> on the test side and pair in the common space of reading labels and unread
> legs. The first is square integrable by (i), the second by the adjoint
> form of (iii), and Cauchy–Schwarz in time gives the bound. ... Only the
> time integral of the pairing is bounded, not that of the operator norm.

Abstract form: if `∫_0^h‖P(t)f‖²≤C₁‖f‖²` for all `f` and
`∫_0^h‖Q(t)^*g‖²≤C₂‖g‖²` for all `g`, then for any continuous weight
`|w|≤1`, `∫_0^h|w(t)⟨g,Q(t)P(t)f⟩|dt≤((C₁+C₂)/2)‖f‖‖g‖`.
-/

namespace SlabHeat3D.FiniteMin
open intervalIntegral Set ContinuousLinearMap

variable {H K G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
local notation "⟪" x ", " y "⟫" => @inner ℝ _ _ x y

theorem time_pairing (P : ℝ → H →L[ℝ] K) (Q : ℝ → K →L[ℝ] G) (hP : Continuous P) (hQ : Continuous Q)
    (w : ℝ → ℝ) (hw : Continuous w) {h C₁ C₂ : ℝ} (hh : 0 ≤ h) (hw1 : ∀ t ∈ Icc 0 h,|w t| ≤ 1)
    (h1 : ∀ f,∫ t in (0)..h,‖P t f‖^2 ≤ C₁*‖f‖^2)
    (h2 : ∀ g,∫ t in (0)..h,‖adjoint (Q t) g‖^2 ≤ C₂*‖g‖^2) (f : H) (g : G) :
    ∫ t in (0)..h,|w t*⟪g, Q t (P t f)⟫| ≤ (C₁+C₂)/2*‖f‖*‖g‖ := by
  have cA : Continuous fun t => adjoint (Q t) := (adjoint (𝕜:=ℝ) (E:=K) (F:=G)).continuous.comp hQ
  have cPf : ∀ f,Continuous fun t => P t f := fun f => hP.clm_apply continuous_const
  have cAg : ∀ g,Continuous fun t => adjoint (Q t) g := fun g => cA.clm_apply continuous_const
  have cL : Continuous fun t => |w t*⟪g, Q t (P t f)⟫| :=
    (hw.mul (continuous_const.inner (hQ.clm_apply (cPf f)))).abs
  by_cases hf : f=0
  · subst hf; simp
  by_cases hg : g=0
  · subst hg; simp
  have nf : 0<‖f‖ := norm_pos_iff.mpr hf
  have ng : 0<‖g‖ := norm_pos_iff.mpr hg
  set u := ‖f‖⁻¹ • f
  set v := ‖g‖⁻¹ • g
  have hu : f=‖f‖ • u := by simp [u,smul_smul,mul_inv_cancel₀ nf.ne']
  have hv : g=‖g‖ • v := by simp [v,smul_smul,mul_inv_cancel₀ ng.ne']
  have nu : ‖u‖=1 := by simp [u,norm_smul,inv_mul_cancel₀ nf.ne']
  have nv : ‖v‖=1 := by simp [v,norm_smul,inv_mul_cancel₀ ng.ne']
  have hpt : ∀ t ∈ Icc 0 h,|w t*⟪g, Q t (P t f)⟫| ≤
      ‖f‖*‖g‖*((‖P t u‖^2+‖adjoint (Q t) v‖^2)/2) := by
    intro t ht
    have e : ⟪g, Q t (P t f)⟫=‖f‖*‖g‖*⟪adjoint (Q t) v, P t u⟫ := by
      have e1 : adjoint (Q t) g=‖g‖ • adjoint (Q t) v := by rw [← map_smul,← hv]
      have e2 : P t f=‖f‖ • P t u := by rw [← map_smul,← hu]
      rw [← adjoint_inner_left,e1,e2,real_inner_smul_left,real_inner_smul_right]; ring
    rw [e,abs_mul,abs_mul,abs_of_pos (mul_pos nf ng)]
    have cs := abs_real_inner_le_norm (adjoint (Q t) v) (P t u)
    have am : ‖adjoint (Q t) v‖*‖P t u‖ ≤ (‖P t u‖^2+‖adjoint (Q t) v‖^2)/2 := by
      nlinarith [sq_nonneg (‖adjoint (Q t) v‖-‖P t u‖)]
    have hfg := mul_pos nf ng
    have hwt := hw1 t ht
    calc |w t| * (‖f‖*‖g‖*|⟪adjoint (Q t) v, P t u⟫|) ≤ 1*(‖f‖*‖g‖*|⟪adjoint (Q t) v, P t u⟫|) :=
          mul_le_mul_of_nonneg_right hwt (by positivity)
      _ ≤ _ := by rw [one_mul]; exact mul_le_mul_of_nonneg_left (cs.trans am) hfg.le
  have cR : Continuous fun t => ‖f‖*‖g‖*((‖P t u‖^2+‖adjoint (Q t) v‖^2)/2) :=
    continuous_const.mul ((((cPf u).norm.pow 2).add ((cAg v).norm.pow 2)).div_const 2)
  calc ∫ t in (0)..h,|w t*⟪g, Q t (P t f)⟫|
      ≤ ∫ t in (0)..h,‖f‖*‖g‖*((‖P t u‖^2+‖adjoint (Q t) v‖^2)/2) :=
        integral_mono_on hh (cL.intervalIntegrable _ _) (cR.intervalIntegrable _ _) hpt
    _ = ‖f‖*‖g‖*(((∫ t in (0)..h,‖P t u‖^2)+∫ t in (0)..h,‖adjoint (Q t) v‖^2)/2) := by
        rw [integral_const_mul,integral_div,integral_add (((cPf u).norm.pow 2).intervalIntegrable _ _)
          (((cAg v).norm.pow 2).intervalIntegrable _ _)]
    _ ≤ ‖f‖*‖g‖*((C₁*‖u‖^2+C₂*‖v‖^2)/2) := by
        gcongr
        · exact h1 u
        · exact h2 v
    _ = (C₁+C₂)/2*‖f‖*‖g‖ := by rw [nu,nv]; ring

end SlabHeat3D.FiniteMin
