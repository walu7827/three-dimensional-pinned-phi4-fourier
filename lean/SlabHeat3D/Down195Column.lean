import SlabHeat3D.Return197Factor
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory
open scoped Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {n M k : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "Mat" => Matrix I I ℝ
local notation "T" => symmetricTensors J (k+3)
local notation "X" => ComplexSlots J (k+3)
local notation "C" => fun (B : Mat) (K : X) => send197 B true (triple197 B (Equiv.refl _) K)
local notation "D₀" => fun (B : Mat) (K : X) => mult197 k • return197 B true (Equiv.refl _) K

theorem column195 (B : Mat) (K : X) (u : Fin (k+1) → J) :
    C B K u=Sum.elim (fun _ => 0)
      (fun i => triple197 B (Equiv.refl _) K (slotTail u) i) (u 0) := by
  change send197 _ _ _ u=_
  unfold send197
  cases h : u 0 <;> simp [siteReadingRow,chartEntry,apply_ite Complex.ofReal,ite_mul]

theorem parts195 (B : Mat) (K : X) :
    Complex.re ∘ C B K=slotReturnColumn B⁻¹ (Complex.re ∘ K) ∧
    Complex.im ∘ C B K=slotReturnColumn B⁻¹ (Complex.im ∘ K) := by
  have e (v : Fin (k+3) → J) : slotPerm (Equiv.refl (Fin (k+3))).symm v=v := rfl
  constructor <;> funext u <;>
    simp only [Function.comp_apply,column195,slotReturnColumn] <;>
    cases u 0 <;>
    simp only [Sum.elim_inl,Sum.elim_inr,Complex.zero_re,Complex.zero_im,triple197,
      slotContract,Complex.re_sum,Complex.im_sum,←Complex.ofReal_mul,
      Complex.re_ofReal_mul,Complex.im_ofReal_mul,Function.comp_apply,e] <;>
    refine sum_congr rfl fun z _ => sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_ <;>
    ring

/-- The R20 factorial adjoint has the sign of the rise before reversal. -/
theorem weighted195 (B : Mat) (K : T) :
    (weightedReturn B⁻¹ K).val=-(D₀ B K.val) := by
  have e := sym_slots_parts (C B K.val)
  rw [(parts195 B K.val).1,(parts195 B K.val).2] at e
  have c : mult197 k=((((k:ℝ)+1)*(k+2)*(k+3):ℝ):ℂ) := by
    unfold mult197
    push_cast
    ring
  funext u
  change _=(-(mult197 k • symSlots (C B K.val))) u
  rw [c]
  apply Complex.ext
  · simpa only [weightedReturn,slotAdjoint,Complex.add_re,Complex.ofReal_re,Complex.mul_I_re,
      Complex.ofReal_im,neg_zero,add_zero,Pi.neg_apply,Pi.smul_apply,smul_eq_mul,
      Complex.neg_re,Complex.re_ofReal_mul,neg_mul,Function.comp_apply] using
      congrArg (fun a => -(((k:ℝ)+1)*(k+2)*(k+3)*a)) (congrFun e.1.symm u)
  · simpa only [weightedReturn,slotAdjoint,Complex.add_im,Complex.ofReal_im,Complex.mul_I_im,
      Complex.ofReal_re,zero_add,Pi.neg_apply,Pi.smul_apply,smul_eq_mul,
      Complex.neg_im,Complex.im_ofReal_mul,neg_mul,Function.comp_apply] using
      congrArg (fun a => -(((k:ℝ)+1)*(k+2)*(k+3)*a)) (congrFun e.2.symm u)

end
end SlabHeat3D.EulerSum
