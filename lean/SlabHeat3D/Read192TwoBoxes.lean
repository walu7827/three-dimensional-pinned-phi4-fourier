import SlabHeat3D.Read192RowBox
namespace SlabHeat3D.EulerSum
open Finset Set Matrix Filter NormedSpace
open scoped Matrix Topology Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "Mat" => Matrix S S ℝ
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "J" => SlabCoord S

local notation "Rows" => Matrix S J ℝ

/-- After taking absolute squares, cover the two actual neighborhoods
separately. The two original read sites need not agree. -/
theorem two_box192 {W : Type} [Fintype W] (B : Mat) (T : S → W → J → ℂ)
    {R : ℕ} {C D : ℝ} {F : Mat} {L : Rows}
    (hf : range192 R F) (hl : near192 id site192 R L) (bf : ‖F‖≤C) (bl : ‖L‖≤D) (x y : S) :
    (∑ i,∑ w,‖(F i x:ℂ)*(∑ z,(oldRow192 B L y z:ℂ)*T i w z)‖^2)≤
      C^2*D^2*(∑ u ∈ box192 R,∑ v ∈ box192 R,∑ b,∑ w,
        ‖physicalSlice192 B (T (shift192 n M u x) w) b (shift192 n M v y)‖^2) := by
  let g := fun i : S => C^2*D^2*(∑ v ∈ box192 R,∑ b,∑ w,
    ‖physicalSlice192 B (T i w) b (shift192 n M v y)‖^2)
  rw [mul_sum]
  apply box_sum192 R x _ g (fun i => by unfold g; positivity)
  · intro i _
    have b := entry192 ((norm_nonneg _).trans bf) (array192 bf) i x
    have c := sum_le_sum (s:=univ) fun w _ =>
      mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) b 2)
        (old_box192 B (T i w) hl bl y) (sq_nonneg _) (sq_nonneg _)
    simp only [norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs]
    apply c.trans_eq
    simp only [←mul_sum]
    rw [sum_comm (s:=univ (α:=W))]
    unfold g
    rw [mul_assoc]
    congr 2
    exact sum_congr rfl fun _ _ => sum_comm
  · intro i far
    rw [slab_steps_symm] at far
    simp [hf i x far]

end
end SlabHeat3D.EulerSum
