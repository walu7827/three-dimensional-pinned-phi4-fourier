import SlabHeat3D.ReturnEnvelope
namespace SlabHeat3D
open Finset MeasureTheory Set Filter
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff Real Topology NNReal ENNReal ComplexConjugate SchwartzMap FourierTransform Matrix
variable {n M : ℕ} [NeZero M]
local notation "N" => Fin (n+1)
local notation "I" => Complex.I

theorem return_sine {k : ℝ} (hk : Real.sin k≠0) (j : ℕ) :
    Real.sin ((-1)^j*k)≠0 := by
  rcases neg_one_pow_eq_or ℝ j with e|e <;> simp [e,hk]

theorem return_travel (d k : ℝ) (j : ℕ) :
    normalTravel d ((-1)^j*k)=normalTravel d k := by
  rcases neg_one_pow_eq_or ℝ j with e|e <;> simp [normalTravel,bandFrequency,e]

private theorem sign_inj : Function.Injective waveSign := by
  intro a b
  cases a <;> cases b <;> norm_num [waveSign]

theorem return_wall (s : Bool) {k : ℝ} (hk : Real.sin k≠0) (j : ℕ) :
    firstWall (!s) ((-1)^j*k)= !(imageWall (firstWall s k) j) := by
  apply sign_inj
  apply mul_right_cancel₀ (return_sine hk j)
  rw [first_wall_sign,wave_sign_flip,wave_sign_flip]
  have a := image_normal_sign (firstWall s k) j
  have b := first_wall_sign s k
  rcases neg_one_pow_eq_or ℝ j with e|e <;>
    simp only [e,one_mul,neg_one_mul,Real.sin_neg,abs_neg] at a ⊢ <;>
    rw [←a] at b <;> linarith

theorem return_last_wall (w : Bool) (j : ℕ) :
    imageWall (!(imageWall w j)) j= !w := by
  apply sign_inj
  apply mul_left_cancel₀ (show (-1:ℝ)^j≠0 by positivity)
  rw [image_normal_sign,wave_sign_flip,wave_sign_flip,←image_normal_sign w j]
  rcases neg_one_pow_eq_or ℝ j with e|e <;> simp [e]

def rayPosition (d X T : ℝ) (s : Bool) (k : ℝ) (j : ℕ) :=
  firstSpan (imageWall (firstWall s k) j) (rayGap d X T s k j)

theorem ray_position_interior {d X T k : ℝ} {s : Bool} {j : ℕ}
    (h : rayGap d X T s k j ∈ Set.Ioo (0:ℝ) 1) :
    rayPosition d X T s k j ∈ Set.Ioo (0:ℝ) 1 := by
  unfold rayPosition firstSpan
  split
  · exact ⟨by linarith [h.2],by linarith [h.1]⟩
  · exact h

theorem return_gap (d X T : ℝ) (s : Bool) {k : ℝ} (hk : Real.sin k≠0) (j : ℕ) :
    rayGap d (rayPosition d X T s k j) T (!s) ((-1)^j*k) j=
      firstSpan (!(firstWall s k)) X := by
  rw [rayGap,return_wall s hk,return_travel,rayPosition,rayGap]
  cases imageWall (firstWall s k) j <;> cases firstWall s k <;> simp [firstSpan] <;> ring

theorem return_position (d X T : ℝ) (s : Bool) {k : ℝ} (hk : Real.sin k≠0) (j : ℕ) :
    rayPosition d (rayPosition d X T s k j) T (!s) ((-1)^j*k) j=X := by
  rw [rayPosition,return_gap d X T s hk,return_wall s hk,return_last_wall]
  cases firstWall s k <;> simp [firstSpan]

theorem exact_ray_position (P : FlightData n) (hn : 0<n) (j : ℕ) (t : ℝ) :
    flightCenter P j t/n=rayPosition P.d (P.b/n) (t/n) P.s P.k j := by
  unfold rayPosition
  rw [←scaled_image_gap P hn]
  change _=firstSpan (imageWall P.wall j) (firstSpan (imageWall P.wall j) _)
  cases imageWall P.wall j <;> simp [firstSpan]

/-- The return centre is exact at the moving slab mass. No rate of
convergence of the transverse mesh point is used. -/
theorem return_flight_twice (P : FlightData n) (hn : 0<n) (hk : Real.sin P.k≠0)
    (j : ℕ) (t : ℝ) : returnFlight (returnFlight P j t) j t=P := by
  have a : flightCenter (returnFlight P j t) j t=P.b := by
    apply (div_left_inj' (show (n:ℝ)≠0 by positivity)).mp
    rw [exact_ray_position _ hn]
    change rayPosition P.d (flightCenter P j t/n) (t/n) (!P.s) ((-1)^j*P.k) j=_
    rw [exact_ray_position P hn,return_position _ _ _ _ hk]
  have e : (-1:ℝ)^j*((-1)^j*P.k)=P.k := by
    rcases neg_one_pow_eq_or ℝ j with h|h <;> simp [h]
  unfold returnFlight at *
  simp only [a,e,Bool.not_not,return_envelope_twice]

end
end SlabHeat3D
