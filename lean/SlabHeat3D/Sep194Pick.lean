import SlabHeat3D.Sep194Read
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter Matrix
open scoped Matrix Topology Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
variable {n M k d : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "Mat" => Matrix I I ℝ
local notation "G" => Matrix J J ℝ
local notation "R" => Matrix I J ℝ
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s

def pick194 (A : G) (b : Bool) : R := fun i => A (if b then .inr i else .inl i)

theorem pick_norm194 (A : G) (b : Bool) : ‖pick194 A b‖≤‖A‖ := by
  apply op192 (norm_nonneg _)
  intro x
  have h := array192 (le_refl ‖A‖) x
  rw [Fintype.sum_sum_type] at h
  cases b
  · exact (le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)).trans h
  · exact (le_add_of_nonneg_left (sum_nonneg fun _ _ => sq_nonneg _)).trans h

omit [NeZero M] in
theorem pick_near194 {A : G} {r : ℕ} (h : near192 site192 site192 r A) (b : Bool) :
    near192 id site192 r (pick194 A b) := by
  intro i x far
  cases b
  · exact h (.inl i) x far
  · exact h (.inr i) x far

theorem pick_chart194 (H : Mat) (b : Bool) :
    pick194 (shortChart H⁻¹) b=rowMatrix192 H 0 b := by
  ext i x
  exact (short_chart_entry _ _ _).trans (reading_row_zero H b i x).symm

theorem recover194 (A : G) (b : Bool) :
    oldRow192 U (pick194 (A*shortChart U) b)=pick194 A b := by
  have h : A*shortChart U*shortChart U⁻¹=A := by
    rw [Matrix.mul_assoc,short_chart_mul,(physical_energy_root_inverse p zero_le_one a s).2.1,
      short_chart_one,Matrix.mul_one]
  exact congrArg (fun D => pick194 D b) h

theorem error194 (A H : G) (b : Bool) :
    ‖pick194 A b-oldRow192 U (pick194 H b)‖≤
      ‖A*shortChart U-H‖*(1+1/ν) := by
  rw [←recover194 p a s A b,oldRow192,oldRow192,←Matrix.sub_mul]
  exact (Matrix.l2_opNorm_mul _ _).trans
    (mul_le_mul (pick_norm194 (A*shortChart U-H) b) (chart_inverse_norm192 p a s)
      (norm_nonneg _) (norm_nonneg _))

end
end SlabHeat3D.EulerSum
