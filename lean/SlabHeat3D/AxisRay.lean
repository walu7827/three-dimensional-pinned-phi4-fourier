import SlabHeat3D.SlabAxes
namespace SlabHeat3D
open MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal Matrix SchwartzMap InnerProductSpace ComplexConjugate Interval ContDiff
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1200000
local notation "μ" => cellLaw.prod waveLaw
local notation "H" => Lp ℂ 2 (cellLaw.prod waveLaw)
local notation "K" => Lp ℂ 2 waveLaw
variable {ν ℓ : ℝ}

private theorem opposite_first (s : Bool) {k : ℝ} (h : Real.sin k≠0) :
    firstWall s (-k)= !(firstWall s k) := by
  rcases lt_or_gt_of_ne h with a|a <;> cases s <;>
    simp [firstWall,waveSign,a,not_lt_of_ge a.le]

private theorem opposite_image (w : Bool) (j : ℕ) :
    imageWall (!w) j= !(imageWall w j) := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [imageWall,ih]

private theorem opposite_span (w : Bool) (X : ℝ) :
    firstSpan (!w) (1-X)=firstSpan w X := by
  cases w <;> simp [firstSpan]

private theorem opposite_position (d X a : ℝ) (s : Bool) {k : ℝ}
    (h : Real.sin k≠0) (j : ℕ) :
    rayPosition d (1-X) a s (-k) j=1-rayPosition d X a s k j := by
  simp only [rayPosition,rayGap,opposite_first s h,opposite_span,opposite_image,
    normalTravel,bandFrequency,Real.cos_neg,Real.sin_neg,abs_neg]
  cases imageWall (firstWall s k) j <;> simp [firstSpan]

theorem axis_ray (ν a : ℝ) (s : Bool) (i : Option Bool) {x : PacketPoint}
    (hx : x ∈ bulkRegular) :
    slabRay ν s a (axisPoint i x)=axisPoint i (slabRay ν s a x) ∧
    rayEnergy ν s a (axisPoint i x)=rayEnergy ν s a x := by
  rcases x with ⟨X,w,y,z⟩
  rcases i with _|(_|_)
  · obtain ⟨k,_,e⟩ := AddCircle.eq_coe_Ico w
    subst w
    have hk := hx.2
    have t := normal_carrier (n:=1) (Fin.last 1) k
    simp only [Fin.val_last,Nat.cast_one,one_mul] at t
    change (fourier 1 (k:WaveCircle)).im≠0 at hk
    rw [t,Complex.exp_ofReal_mul_I_im] at hk
    simp only [slabRay,axisPoint,axisPosition,axisWave,reflectNormal,←AddCircle.coe_neg,
      ray_count_coe,ray_leg_coe,ray_energy_coe,rayEndpoint,opposite_position _ _ _ s hk,
      endpointLeg,opposite_first s hk,opposite_span,normalTravel,wallReflectivity,
      bandFrequency,Real.cos_neg,Real.sin_neg,abs_neg,mul_neg,and_self]
  · simp only [slabRay,axisPoint,axisPosition,axisWave,id_eq,rayCount,rayLegMap,rayEnergy,
      limitingNormalMass,axis_cos,rayEndpoint,and_self]
  · simp only [slabRay,axisPoint,axisPosition,axisWave,id_eq,rayCount,rayLegMap,rayEnergy,
      limitingNormalMass,axis_cos,rayEndpoint,and_self]

private theorem opposite_read (d X ℓ : ℝ) (s : Bool) {k : ℝ} (h : Real.sin k≠0)
    (F : ℝ → ℂ) :
    rayRead d (1-X) ℓ (-k) s F= -rayRead d X ℓ k s F := by
  have e (w : Bool) : impactSign (!w)= -impactSign w := by cases w <;> simp [impactSign]
  simp only [rayRead,impactTime,hitMass,opposite_first s h,opposite_image,opposite_span,e,
    wallReflectivity,normalTravel,bandFrequency,Real.cos_neg,Real.sin_neg,abs_neg,neg_mul,tsum_neg]

theorem axis_face_read (ν ℓ : ℝ) (i : Option Bool) (x : PacketPoint) (s : Bool) (F : ℝ → ℂ) :
    faceRead ν ℓ (axisPosition i x.1) (axisWave i x.2) s F=
      axisSign i*faceRead ν ℓ x.1 x.2 s F := by
  rcases x with ⟨X,w,y,z⟩
  obtain ⟨k,_,e⟩ := AddCircle.eq_coe_Ico w
  subst w
  rcases i with _|(_|_)
  · simp only [axisPosition,axisWave,reflectNormal,axisSign,←AddCircle.coe_neg,face_read_ray,
      Real.sin_neg,neg_eq_zero,neg_one_mul]
    split
    · simp
    next h => exact opposite_read _ _ _ _ h _
  · simp only [axisPosition,axisWave,axisSign,id_eq,face_read_ray,limitingNormalMass,axis_cos,one_mul]
  · simp only [axisPosition,axisWave,axisSign,id_eq,face_read_ray,limitingNormalMass,axis_cos,one_mul]

end
end SlabHeat3D
