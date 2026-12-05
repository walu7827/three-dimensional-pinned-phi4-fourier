import SlabHeat3D.FaceHistory
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000


private theorem next_wall (w : Bool) (i : ℕ) : imageWall w (i+1)=imageWall (!w) i := by
  induction i with
  | zero => rfl
  | succ i ih => exact congrArg Bool.not ih

private theorem next_direction {k : ℝ} (hk : Real.sin k≠0) :
    firstWall false (-k)= !(firstWall false k) := by
  rcases lt_or_gt_of_ne hk with a|a <;> simp [firstWall,waveSign,a,a.not_gt]

private theorem reflected_mass (d : ℝ) {k : ℝ} (hk : Real.sin k≠0) (i : ℕ) :
    hitMass d k false (i+1)=(wallReflectivity d k:ℂ)*hitMass d (-k) false i := by
  have e : wallReflectivity d (-k)=wallReflectivity d k := by
    simp [wallReflectivity,bandFrequency]
  rw [hitMass,hitMass,next_direction hk,next_wall,e,pow_succ]
  push_cast
  ring

private theorem reflected_delay (d X ℓ : ℝ) {k : ℝ} (hk : Real.sin k≠0) (i : ℕ) :
    ℓ*impactTime d X false k (i+1)=ℓ*impactTime d X false k 0+
      ℓ*impactTime d (if firstWall false k then 1 else 0) false (-k) i := by
  have e : normalTravel d (-k)=normalTravel d k := by simp [normalTravel,bandFrequency]
  have a (w : Bool) : firstSpan (!w) (if w then 1 else 0)=1 := by cases w <;> simp [firstSpan]
  rw [impactTime,impactTime,impactTime,next_direction hk,a,e,Nat.cast_add,Nat.cast_one,Nat.cast_zero]
  ring

/-- Follow the backward characteristic to the first wall. If it has
not been reached there is no signal. Otherwise read the bath sign and
continue with the reflected direction and exactly the energy factor R. -/
theorem ray_step_reflection {d k ℓ : ℝ} (hd : 0<d) (hk : Real.sin k≠0) (hl : 0<ℓ)
    (X r : ℝ) :
    let w := firstWall false k
    let D := ℓ*impactTime d X false k 0
    rayRead d X ℓ k false (fun u => hitBy u r)=
      if D≤r then impactSign w*((1-wallReflectivity d k)/2:ℝ)+
        (wallReflectivity d k:ℂ)*rayRead d (if w then 1 else 0) ℓ (-k) false
          (fun u => hitBy u (r-D))
      else 0 := by
  intro w D
  split
  next h =>
    have a := (ray_read_summable hd hk X ℓ false (fun u => hit_by_bound u r)).of_norm
    unfold rayRead
    rw [a.tsum_eq_zero_add,←tsum_mul_left]
    congr 1
    · simp [hitMass,imageWall,hitBy,show ℓ*impactTime d X false k 0≤r from h,w]
    · apply tsum_congr
      intro i
      rw [reflected_mass d hk,reflected_delay d X ℓ hk,mul_assoc]
      have e (u : ℝ) : hitBy (D+u) r=hitBy u (r-D) := by
        simp only [hitBy,le_sub_iff_add_le,add_comm D]
      exact congrArg (fun x => (wallReflectivity d k:ℂ)*(hitMass d (-k) false i*x)) (e _)
  next h =>
    unfold rayRead
    refine (tsum_congr (g := fun _ => (0:ℂ)) ?_).trans tsum_zero
    intro i
    have e : D≤ℓ*impactTime d X false k i := by
      unfold D impactTime
      apply mul_le_mul_of_nonneg_left _ hl.le
      apply div_le_div_of_nonneg_right _ (normal_travel_pos hd hk).le
      simp
    exact mul_eq_zero_of_right _ (show hitBy (ℓ*impactTime d X false k i) r=0 from if_neg (fun v => h (e.trans v)))

/-- R1 incoming boundary rule along the actual free characteristic.
At a wall the remaining trace is taken in the reflected normal mode. -/
theorem zero_collision_characteristic {ν ℓ k : ℝ} (p : 0<ν) (hl : 0<ℓ)
    (hk : Real.sin k≠0) (x r : ℝ) (y z : WaveCircle) :
    let d := limitingNormalMass ν y z
    let w := firstWall false k
    let D := ℓ*impactTime d (x/ℓ) false k 0
    zeroCollisionStep ν ℓ x r ((k:WaveCircle),y,z)=
      if D≤r then impactSign w*((1-wallReflectivity d k)/2:ℝ)+
        (wallReflectivity d k:ℂ)*zeroCollisionStep ν ℓ (if w then ℓ else 0) (r-D)
          (reflectNormal ((k:WaveCircle),y,z))
      else 0 := by
  have e (w : Bool) : (if w then ℓ else 0)/ℓ=(if w then 1 else 0) := by
    cases w <;> simp [hl.ne']
  simp only [zeroCollisionStep,reflectNormal,←AddCircle.coe_neg,face_read_ray,
    Real.sin_neg,neg_eq_zero,if_neg hk,e]
  exact ray_step_reflection (limit_mass_positive p y z) hk hl (x/ℓ) r

theorem zero_collision_initial {ν ℓ x : ℝ} (p : 0<ν) (hx : x ∈ Set.Ioo (0:ℝ) ℓ)
    (w : SlabWave) : zeroCollisionStep ν ℓ x 0 w=0 := by
  have hl := hx.1.trans hx.2
  rcases w with ⟨a,y,z⟩
  obtain ⟨k,_,e⟩ := AddCircle.eq_coe_Ico a
  subst a
  by_cases h : Real.sin k=0
  · simp only [zeroCollisionStep,face_read_ray,h,if_true]
  have b : 0<firstSpan (firstWall false k) (x/ℓ) := by
    unfold firstSpan
    split
    · exact sub_pos.mpr ((div_lt_one hl).mpr hx.2)
    · exact div_pos hx.1 hl
  have t := mul_pos hl (div_pos b (normal_travel_pos (limit_mass_positive p y z) h))
  rw [zero_collision_characteristic p hl h]
  simp only [impactTime,Nat.cast_zero,add_zero,if_neg (not_le.mpr t)]

end
end SlabHeat3D
