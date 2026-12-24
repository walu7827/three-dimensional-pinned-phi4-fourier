import SlabHeat3D.M6Laplace

/-! # M6, R27 §4: the two geometric facts about backward rays

For a nongrazing wave, before its first wall hit the backward ray moves along the
fiber, `ray_a(X,k)=(firstSpan w (f-τa),k)` with `f` the distance to the first wall
`w`. After the hit it is the backward ray of the reflected wave `ϑk` started at the
wall, with one more reflection factor `R`.
-/

namespace SlabHeat3D
open MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology
set_option maxHeartbeats 1200000

/-- The position of wall `w`. -/
def wallPos (w : Bool) : ℝ := if w then 1 else 0

theorem image_wall_flip (w : Bool) (j : ℕ) : imageWall (!w) j= !(imageWall w j) := by
  induction j with
  | zero => rfl
  | succ j ih => simp [imageWall, ih]

theorem first_wall_neg {k : ℝ} (hk : Real.sin k≠0) (s : Bool) :
    firstWall s (-k)= !(firstWall s k) := by
  unfold firstWall
  rw [Real.sin_neg]
  rcases lt_or_gt_of_ne hk with h|h <;> cases s <;> simp [waveSign] <;> grind

theorem first_span_wall (w : Bool) : firstSpan (!w) (wallPos w)=1 := by
  cases w <;> simp [firstSpan, wallPos]

theorem first_span_mem {w : Bool} {X : ℝ} (hX : X ∈ Icc (0:ℝ) 1) : firstSpan w X ∈ Icc (0:ℝ) 1 := by
  cases w <;> simp only [firstSpan, Bool.false_eq_true, ↓reduceIte, mem_Icc] <;>
    constructor <;> linarith [hX.1, hX.2]

theorem normal_travel_neg (d k : ℝ) : normalTravel d (-k)=normalTravel d k := by
  simpa using return_travel d k 1

theorem wall_reflectivity_neg (d k : ℝ) : wallReflectivity d (-k)=wallReflectivity d k := by
  simp [wallReflectivity, bandFrequency]

variable {ν : ℝ} (p : 0<ν)

/-- **The first leg.** -/
theorem ray_first_leg {X k a : ℝ} {y z : WaveCircle}
    (ha : 0 ≤ a) (hlt : normalTravel (limitingNormalMass ν y z) k*a<
      firstSpan (firstWall false k) X) :
    slabRay ν false a (X,(k:WaveCircle),y,z)=
      (firstSpan (firstWall false k) (firstSpan (firstWall false k) X-
        normalTravel (limitingNormalMass ν y z) k*a),(k:WaveCircle),y,z) ∧
    rayEnergy ν false a (X,(k:WaveCircle),y,z)=1 := by
  have c : endpointLeg (limitingNormalMass ν y z) X false k a=0 := by
    unfold endpointLeg
    rw [Nat.floor_eq_zero]; linarith
  refine ⟨?_, ?_⟩
  · rw [slabRay, ray_count_coe, c, ray_leg_coe]
    simp [rayEndpoint, rayPosition, rayGap, imageWall]
  · rw [ray_energy_coe, c, pow_zero]

include p in
/-- **The wall semigroup.** -/
theorem ray_wall_step {X k a : ℝ} {y z : WaveCircle} (hk : Real.sin k≠0)
    (hge : firstSpan (firstWall false k) X ≤ normalTravel (limitingNormalMass ν y z) k*a) :
    let τ := normalTravel (limitingNormalMass ν y z) k
    let a' := a-firstSpan (firstWall false k) X/τ
    let x' : PacketPoint := (wallPos (firstWall false k),((-k:ℝ):WaveCircle),y,z)
    slabRay ν false a (X,(k:WaveCircle),y,z)=slabRay ν false a' x' ∧
    rayEnergy ν false a (X,(k:WaveCircle),y,z)=
      wallReflectivity (limitingNormalMass ν y z) k*rayEnergy ν false a' x' := by
  intro τ a' x'
  have hd := limit_mass_positive p y z
  have hτ : 0<τ := normal_travel_pos hd hk
  have hw' : firstWall false (-k)= !(firstWall false k) := first_wall_neg hk false
  have hf' : firstSpan (firstWall false (-k)) (wallPos (firstWall false k))=1 := by
    rw [hw']; exact first_span_wall _
  have ht' : normalTravel (limitingNormalMass ν y z) (-k)=τ := normal_travel_neg _ k
  have ea : τ*a'=τ*a-firstSpan (firstWall false k) X := by simp only [a']; field_simp
  have c' : endpointLeg (limitingNormalMass ν y z) (wallPos (firstWall false k)) false (-k) a'=
      ⌊τ*a-firstSpan (firstWall false k) X⌋₊ := by
    unfold endpointLeg; rw [ht', hf', ea]; ring_nf
  have c : endpointLeg (limitingNormalMass ν y z) X false k a=
      ⌊τ*a-firstSpan (firstWall false k) X⌋₊+1 := by
    unfold endpointLeg
    rw [show normalTravel (limitingNormalMass ν y z) k*a+1-firstSpan (firstWall false k) X=
      (τ*a-firstSpan (firstWall false k) X)+1 by ring]
    exact Nat.floor_add_one (by linarith)
  refine ⟨?_, ?_⟩
  · rw [slabRay, slabRay, ray_count_coe, ray_count_coe, c, c', ray_leg_coe, ray_leg_coe]
    simp only [rayEndpoint, rayPosition, rayGap]
    rw [hw', image_wall_flip, ht', first_span_wall, imageWall]
    congr 1
    · congr 1
      push_cast
      rw [ea]; ring
    · congr 2
      push_cast; ring
  · rw [ray_energy_coe, ray_energy_coe, c, c', wall_reflectivity_neg, pow_succ]; ring

end
end SlabHeat3D
