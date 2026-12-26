import SlabHeat3D.M4GradedEq

/-!
# M4: the norm of a slot observable

technical.tex, (289): the positive weighted norm of `Z_{\rm pol}=\sum_iO_{j_i}Z_i` is read from the
tensor energy. By the Gram identity of a diagonal grade estimate,
`‖O_jZ‖^2=j!\langle Z,EZ\rangle` and `|EZ-Z|\le εr|Z|`, so `‖O_jZ‖^2\le j!(1+εr)|Z|^2`
(`slotObs_norm_sq_le`): one factor `1+εr`, not `C^j`.
-/

namespace SlabHeat3D
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ComplexConjugate InnerProductSpace

variable {n M i : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Ph" => Phase n M

/-- Cauchy–Schwarz for a real array read against the real part of a complex one. -/
theorem sum_mul_re_le {ι : Type*} [Fintype ι] (a : ι → ℝ) (w : ι → ℂ) :
    ∑ t,a t*(w t).re ≤ Real.sqrt (∑ t,a t^2)*cLength w := by
  have h1 : ∑ t,a t*(w t).re ≤ Real.sqrt (∑ t,a t^2)*Real.sqrt (∑ t,(w t).re^2) :=
    Real.sum_mul_le_sqrt_mul_sqrt _ _ _
  refine h1.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (sum_le_sum fun t _ => ?_)) (Real.sqrt_nonneg _))
  rw [Complex.sq_norm, Complex.normSq_apply]; nlinarith [mul_self_nonneg (w t).im]

theorem cLength_cSlots_sq {d : ℕ} (a : SlotArray J d) : cLength (cSlots a)=Real.sqrt (∑ t,a t^2) := by
  unfold cLength cMass cSlots; congr 1; exact sum_congr rfl fun t _ => by rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]

variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)

include hν hg he in
/-- **The norm of a slot observable.** `‖O_jZ‖^2\le j!(1+εr)|Z|^2`. -/
theorem slotObs_norm_sq_le {r : ℝ} {O : symmetricTensors J (2*i+1+1) →ₗ[ℂ] (Ph → ℂ)} {E Q}
    {U : Matrix I I ℝ} (hD : DiagonalGradeEstimate U ν g ε r O E Q) (hεr : 0 ≤ ε*r)
    {a : SlotArray J (2*i+2)} (ha : SlotSymmetric a) :
    ‖(slotObservable hν hg he (d:=2*i) U a).val‖^2 ≤ ((2*i+2).factorial:ℝ)*(1+ε*r)*∑ t,a t^2 := by
  rw [← real_inner_self_eq_norm_sq, real_gram_pair hν hg he hD ha ha]
  have hf : (0:ℝ) ≤ ((2*i+2).factorial:ℝ) := Nat.cast_nonneg _
  have hsplit : ∑ t,a t*((E (symC a ha)).val t).re =
      ∑ t,a t^2+∑ t,a t*(((E (symC a ha)).val-(symC a ha).val) t).re := by
    rw [← sum_add_distrib]; refine sum_congr rfl fun t _ => ?_
    simp only [Pi.sub_apply, Complex.sub_re, symC, cSlots, Complex.ofReal_re]; ring
  have hcs := sum_mul_re_le a ((E (symC a ha)).val-(symC a ha).val)
  have hnear := hD.near (symC a ha)
  have hL : cLength (symC a ha).val=Real.sqrt (∑ t,a t^2) := cLength_cSlots_sq a
  rw [hL] at hnear
  have hS : Real.sqrt (∑ t,a t^2)*Real.sqrt (∑ t,a t^2)=∑ t,a t^2 :=
    Real.mul_self_sqrt (sum_nonneg fun t _ => sq_nonneg _)
  have h2 : ∑ t,a t*(((E (symC a ha)).val-(symC a ha).val) t).re ≤ ε*r*∑ t,a t^2 := by
    refine hcs.trans ?_
    calc Real.sqrt (∑ t,a t^2)*cLength ((E (symC a ha)).val-(symC a ha).val)
        ≤ Real.sqrt (∑ t,a t^2)*(ε*r*Real.sqrt (∑ t,a t^2)) :=
          mul_le_mul_of_nonneg_left hnear (Real.sqrt_nonneg _)
      _ = ε*r*(Real.sqrt (∑ t,a t^2)*Real.sqrt (∑ t,a t^2)) := by ring
      _ = ε*r*∑ t,a t^2 := by rw [hS]
  rw [hsplit]
  calc ((2*i+2).factorial:ℝ)*(∑ t,a t^2+∑ t,a t*(((E (symC a ha)).val-(symC a ha).val) t).re)
      ≤ ((2*i+2).factorial:ℝ)*(∑ t,a t^2+ε*r*∑ t,a t^2) := mul_le_mul_of_nonneg_left (by linarith) hf
    _ = _ := by ring

end
end SlabHeat3D
