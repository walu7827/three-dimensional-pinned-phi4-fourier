import SlabHeat3D.GradeReversal
import SlabHeat3D.GradeParts
namespace SlabHeat3D
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false

open scoped ComplexConjugate
variable {n M k l : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Ph" => Phase n M
local notation "Pol" => ParityPolynomial (Phase n M)
local notation "TG" => Function.HasTemperateGrowth
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
local notation "γ" => gibbs n M ν g ε
local notation "Θ" => momentumReverse (n:=n) (M:=M)
local notation "L" => equilibriumAction ν g ε
variable {B : Matrix (Site n M) (Site n M) ℝ}


/-- The paper's R* with the upper/lower factorial ratio already
included. slotAdjoint contracts three positions and returns momentum. -/
def weightedReturn (A : Matrix I I ℝ) (K : symmetricTensors J (k+3)) :
    symmetricTensors J (k+1) :=
  ⟨fun t => (slotAdjoint A (Complex.re ∘ K.val) t:ℂ)+
      (slotAdjoint A (Complex.im ∘ K.val) t:ℂ)*Complex.I,by
    intro p t; simp only [slot_adjoint_symmetric A _ p t]⟩

theorem reverse_test_pair (H K : symmetricTensors J k) :
    (∑ t,conj ((reverseTensor H).val t)*K.val t)=
      ∑ t,conj (H.val t)*(reverseTensor K).val t := by
  apply sum_congr rfl
  intro t _
  simp only [reverseTensor,map_mul,Complex.conj_ofReal]
  ring

private theorem complex_pair_split (a b : ComplexSlots J k) :
    ((k.factorial:ℂ)*∑ t,conj (a t)*b t).re=
      slotMetric 1 (Complex.re ∘ a) (Complex.re ∘ b)+
      slotMetric 1 (Complex.im ∘ a) (Complex.im ∘ b) ∧
    ((k.factorial:ℂ)*∑ t,conj (a t)*b t).im=
      slotMetric 1 (Complex.re ∘ a) (Complex.im ∘ b)-
      slotMetric 1 (Complex.im ∘ a) (Complex.re ∘ b) := by
  simp [slotMetric,slotPair,Complex.re_sum,Complex.im_sum,sum_add_distrib,
    sub_eq_add_neg,sum_neg_distrib,mul_add]

theorem factorial_return_pair (A : Matrix I I ℝ) (H : symmetricTensors J (k+1))
    (K : symmetricTensors J (k+3)) :
    ((k+3).factorial:ℂ)*(∑ t,conj ((raisedTensor A H).val t)*K.val t)=
      ((k+1).factorial:ℂ)*(∑ t,conj (H.val t)*(weightedReturn A K).val t) := by
  have s {d : ℕ} (a : symmetricTensors J d) (p : ℂ → ℝ) : SlotSymmetric (p ∘ a.val) :=
    fun e t => congrArg p (a.property e t)
  have eq (p q : ℂ → ℝ) := slot_metric_adjoint A 1 (s H p) (s K q)
  have r : Complex.re ∘ (weightedReturn A K).val=slotAdjoint A (Complex.re ∘ K.val) := by
    funext t; simp [weightedReturn]
  have i : Complex.im ∘ (weightedReturn A K).val=slotAdjoint A (Complex.im ∘ K.val) := by
    funext t; simp [weightedReturn]
  have a := complex_pair_split (raisedTensor A H).val K.val
  have b := complex_pair_split H.val (weightedReturn A K).val
  rw [r,i] at b
  have rr : Complex.re ∘ (raisedTensor A H).val=slotRaise A (Complex.re ∘ H.val) :=
    complex_raise_re _ _
  have ri : Complex.im ∘ (raisedTensor A H).val=slotRaise A (Complex.im ∘ H.val) :=
    complex_raise_im _ _
  rw [rr,ri,eq,eq,eq,eq] at a
  exact Complex.ext (a.1.trans b.1.symm) (a.2.trans b.2.symm)

end
end SlabHeat3D
