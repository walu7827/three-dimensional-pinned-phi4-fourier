import SlabHeat3D.SlidingCount
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
variable {n : ℕ}
local notation "N" => Fin (n+1)
/-- R6 after (51). Each start b carries the same normalization. -/
def slideWeight (L : ℕ) (b r : N) : ℂ :=
  (slideBit L (r-b):ℂ)/(Real.sqrt L:ℂ)

private theorem bit_div_square {L : ℕ} (x : ℝ) :
    ‖(x:ℂ)/(Real.sqrt L:ℂ)‖^2=x^2/L := by
  rw [norm_div,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    div_pow,sq_abs,sq_abs,Real.sq_sqrt (by positivity)]

theorem slide_partition {L : ℕ} (pos : 0<L) (h : L≤n+1) (r : N) :
    ∑ b,‖slideWeight L b r‖^2=1 := by
  have e (x : N) : slideBit L x^2=slideBit L x := by unfold slideBit; split <;> norm_num
  simp only [slideWeight,bit_div_square,e,←sum_div]
  have t : (∑ b,slideBit L (r-b))=∑ x : N,slideBit L x := Equiv.sum_comp (Equiv.subLeft r) _
  rw [t,slide_count h,div_self (by positivity)]

theorem slide_commutator {L : ℕ} (pos : 0<L) (h : L≤n+1) (r : N) (k : ℤ) :
    ∑ b,‖slideWeight L b r-slideWeight L b (r+(k:N))‖^2≤2*|(k:ℝ)|/L := by
  have e (b : N) :
      ‖slideWeight L b r-slideWeight L b (r+(k:N))‖^2=
      |slideBit L (r-b+(k:N))-slideBit L (r-b)|/L := by
    rw [norm_sub_rev,slideWeight,slideWeight,←sub_div,←Complex.ofReal_sub,bit_div_square,
      show r+(k:N)-b=r-b+(k:N) by abel]
    unfold slideBit
    split_ifs <;> norm_num
  simp_rw [e]
  have t : (∑ b,|slideBit L (r-b+(k:N))-slideBit L (r-b)|)=
      ∑ x : N,|slideBit L (x+(k:N))-slideBit L x| :=
    Equiv.sum_comp (Equiv.subLeft r) (fun x => |slideBit L (x+(k:N))-slideBit L x|)
  rw [←sum_div,t]
  exact div_le_div_of_nonneg_right (slide_crossings pos h k) (by positivity)

end
end SlabHeat3D
