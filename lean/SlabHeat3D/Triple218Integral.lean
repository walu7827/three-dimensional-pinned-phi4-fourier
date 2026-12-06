import SlabHeat3D.Triple218Action
import SlabHeat3D.Triple218Time
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology NNReal ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192
open scoped ContDiff
variable {n M l : ℕ} [NeZero M]
variable (U : Matrix (Site n M) (Site n M) ℝ) (ε : ℝ) (P Q : RealPoly211) (K : ℕ)
variable (H : SlotLevel n M l 0) (g : ℝ → ℂ)
local notation "A" => drift214 U ε P Q
local notation "Z" => state214 U ε P Q K H g
local notation "F" => fun t : ℝ => NormedSpace.exp (t • A)

variable {B : ℝ}

/-- The surviving integral still has the original damping, small drift,
time shift and moving endpoint. It is zero for negative r. -/
def newIntegral218 (i : ℕ) (r : ℝ) : SlotLevel n M l i :=
    ∫ t in Icc (0:ℝ) ((n:ℝ)*r),Real.exp (-damping214 l K (i+1)*t/n) •
      newAction218 U (F t) (Z i (r-t/n))

open private ordered218 from SlabHeat3D.Old218Piece

private theorem past_piece218 (sw : tsupport g ⊆ Ioo 0 B) (i : ℕ) {r : ℝ} (hr : r≤0) :
    piece218 U ε P Q K H g i r=0 := by
  rw [piece218,linearConvolution,intervalIntegral.integral_symm]
  apply smul_eq_zero_of_right
  rw [neg_eq_zero]
  refine Eq.trans ?_ (intervalIntegral.integral_zero (a:=r) (b:=0) (μ:=volume))
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hr] at ht
  have z := past_zero214 U ε P Q K H g sw i ht.2
  have zero : rawRise U⁻¹ (symSlots (0 : SlotLevel n M l i))=0 :=
    (ordered218 U (2*(l+i)+3)).map_zero
  simp only [z,zero,map_zero]

/-- Equality on the whole real line also identifies the derivative at
the endpoints of the macroscopic time window. -/
theorem new_integral218 (hn : 0<n) (cg : Continuous g) (sw : tsupport g ⊆ Ioo 0 B)
    (i : ℕ) (r : ℝ) :
    newIntegral218 U ε P Q K H g i r=
      newReturn218 U (2*(l+i)+3) (piece218 U ε P Q K H g i r) := by
  rcases le_or_gt 0 r with hr|hr
  · rw [piece_integral218 U ε P Q K H g hn i hr]
    let y := fun t : ℝ => Real.exp (-damping214 l K (i+1)*t/n) •
      tensor214 (F t) (rawRise U⁻¹ (symSlots (Z i (r-t/n))))
    have c : Continuous y := Continuous.smul (by fun_prop)
      (tensor_cont215 A (raw_cont215 U⁻¹
        (symMap215.continuous.comp ((state_cont214 U ε P Q K H cg i).comp (by fun_prop)))))
    have m := (newReturn218 U (2*(l+i)+3)).integral_comp_comm
      (show Integrable y (volume.restrict (Icc (0:ℝ) ((n:ℝ)*r))) from
        c.continuousOn.integrableOn_compact isCompact_Icc)
    simpa only [newIntegral218,newAction218,y,map_smul] using m
  · rw [past_piece218 U ε P Q K H g sw i hr.le,map_zero,newIntegral218,
      Icc_eq_empty_of_lt (mul_neg_of_pos_of_neg (by positivity : 0<(n:ℝ)) hr),setIntegral_empty]

theorem new_deriv218 (hn : 0<n) {w : ℝ → ℂ} (cw : ContDiff ℝ ∞ w)
    (sw : tsupport w ⊆ Ioo 0 B) (i : ℕ) (r : ℝ) :
    HasDerivAt (newIntegral218 U ε P Q K H w i)
      (newIntegral218 U ε P Q K H (deriv w) i r) r := by
  rw [funext (new_integral218 U ε P Q K H w hn cw.continuous sw i),
    new_integral218 U ε P Q K H (deriv w) hn (cw.continuous_deriv (by simp))
      (tsupport_deriv_subset.trans sw)]
  exact (newReturn218 U (2*(l+i)+3)).hasFDerivAt.comp_hasDerivAt r
    (piece_deriv218 U ε P Q K H cw sw i r)

end
end SlabHeat3D.EulerSum
