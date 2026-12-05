import SlabHeat3D.MovingPhase
namespace SlabHeat3D
open Finset MeasureTheory Set Filter
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff Real Topology NNReal ENNReal ComplexConjugate SchwartzMap FourierTransform Matrix
variable {n M : ℕ} [NeZero M]
local notation "N" => Fin (n+1)
local notation "I" => Complex.I

def firstSpan (w : Bool) (X : ℝ) := if w then 1-X else X

def normalTravel (d k : ℝ) := |Real.sin k|/bandFrequency d k

theorem first_speed (d : ℝ) (s : Bool) (k : ℝ) :
    waveSign (firstWall s k)*flightSpeed d s k=normalTravel d k := by
  unfold flightSpeed normalTravel
  rw [←mul_div_assoc,←mul_div_assoc,mul_left_comm,first_wall_sign,←mul_assoc,
    ←sq,wave_sign_sq,one_mul]

private theorem forward_distance (n : ℕ) (w : Bool) (b : ℝ) (J : ℕ) :
    waveSign (imageWall w J)*(wallRow n (imageWall w J)-imageCenter n w b J)=
      waveSign w*(wallRow n w-b)+J*n := by
  induction J with
  | zero => simp [imageWall,imageCenter]
  | succ J ih =>
    rw [imageCenter,imageWall,Nat.cast_succ]
    cases e : imageWall w J <;> rw [e] at ih <;>
      simp only [Bool.not_false,Bool.not_true,wallRow,waveSign,if_true,Bool.false_eq_true,if_false] at ih ⊢ <;>
      linear_combination ih

private theorem signed_le (w : Bool) (r : ℝ) : waveSign w*r≤|r| := by
  cases w
  · simpa [waveSign] using neg_le_abs r
  · simpa [waveSign] using le_abs_self r

/-- Distances of the two unpaired packets from their respective walls.
The first moves away, the last approaches its next collision. -/
theorem unpaired_distances (P : FlightData n) (hn : 0<n) (J : ℕ) (t : ℝ) :
    (1-firstSpan P.wall (P.b/n))*n+normalTravel P.d P.k*t≤
      |wallRow n (!P.wall)-flightCenter P 0 t| ∧
    (firstSpan P.wall (P.b/n)+J)*n-normalTravel P.d P.k*t≤
      |wallRow n (imageWall P.wall J)-flightCenter P J t| := by
  have nz : (n:ℝ)≠0 := by positivity
  have a : firstSpan P.wall (P.b/n)*n=waveSign P.wall*(wallRow n P.wall-P.b) := by
    cases P.wall <;> simp [firstSpan,waveSign,wallRow] <;> field_simp
  have b : waveSign (!P.wall)*(wallRow n (!P.wall)-P.b)=
      (n:ℝ)-waveSign P.wall*(wallRow n P.wall-P.b) := by
    cases P.wall <;> simp [waveSign,wallRow]
  have v : waveSign P.wall*flightSpeed P.d P.s P.k=normalTravel P.d P.k :=
    first_speed P.d P.s P.k
  constructor
  · apply le_trans _ (signed_le (!P.wall) _)
    rw [flightCenter,imageCenter,pow_zero,sub_mul,a,←v]
    rw [←sub_sub,mul_sub (waveSign (!P.wall)),b,wave_sign_flip]
    exact le_of_eq (by ring)
  · apply le_trans _ (signed_le (imageWall P.wall J) _)
    rw [flightCenter,add_mul,a,←v]
    rw [←sub_sub,mul_sub (waveSign (imageWall P.wall J)),forward_distance,
      ←mul_assoc (waveSign (imageWall P.wall J)),←mul_assoc (waveSign (imageWall P.wall J)),
      mul_comm (waveSign (imageWall _ _)) ((-1:ℝ)^J),image_normal_sign]

end
end SlabHeat3D
