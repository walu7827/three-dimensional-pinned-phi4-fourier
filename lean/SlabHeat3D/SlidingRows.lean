import SlabHeat3D.SlidingCount
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
variable {n : ℕ}
local notation "N" => Fin (n+1)
/-- One periodic position character. The bound uses the forward offset
in the window, even when the representative of the output row wraps. -/
theorem sliding_row_phase (p : ℤ) (h : ℕ) :
    ‖rowPhase p h n-1‖≤2*π*|(p:ℝ)| *((h:ℝ)/((n:ℝ)+1)) := by
  have a := Real.norm_exp_I_mul_ofReal_sub_one_le
    (x:=2*π*(p:ℝ)*((h:ℝ)/((n:ℝ)+1)))
  rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos (by positivity : 0<2*π),
    abs_of_nonneg (by positivity : 0≤(h:ℝ)/((n:ℝ)+1))] at a
  refine le_trans (le_of_eq ?_) a
  unfold rowPhase
  push_cast
  congr 3
  ring

def positionCost (p : ℤ) (c : ℂ) (L n : ℕ) :=
  ‖c‖*(2*π*|(p:ℝ)| *((L:ℝ)/((n:ℝ)+1)))

theorem sliding_row_error (p : ℤ) (c : ℂ) {L : ℕ} (b r : N) (hr : (r-b).val<L) :
    ‖c*fourier p (unitAngle (rowPosition r))-c*fourier p (unitAngle (rowPosition b))‖≤
      positionCost p c L n := by
  let h := (r-b).val
  have e : b+((h:ℤ):N)=r := by
    rw [Int.cast_natCast,Fin.cast_val_eq_self,add_sub_cancel]
  have a := row_character_shift p (h:ℤ) b
  rw [e] at a
  rw [a,←mul_sub,←sub_one_mul,norm_mul,norm_mul,show ‖fourier p (unitAngle (rowPosition b))‖=1 from Circle.norm_coe _,mul_one]
  refine mul_le_mul_of_nonneg_left ((sliding_row_phase p h).trans ?_) (norm_nonneg c)
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (show (h:ℝ)≤L by exact_mod_cast hr.le) (by positivity)) (by positivity)

end
end SlabHeat3D
