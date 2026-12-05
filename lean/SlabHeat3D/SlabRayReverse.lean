import SlabHeat3D.SlabRay
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal Matrix SchwartzMap InnerProductSpace ComplexConjugate Interval ContDiff
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000

variable {ν a : ℝ}

private theorem reverse_count (d X a : ℝ) (s : Bool) {k : ℝ} (hk : Real.sin k≠0)
    (hx : X ∈ Ioo (0:ℝ) 1) (j : ℕ) :
    endpointLeg d (rayPosition d X a s k j) (!s) ((-1)^j*k) a=j := by
  have e := return_gap d X a s hk j
  have v : firstSpan (!(firstWall s k)) X ∈ Ioo (0:ℝ) 1 := by
    unfold firstSpan
    split
    · exact ⟨by linarith [hx.2],by linarith [hx.1]⟩
    · exact hx
  rw [←e,rayGap] at v
  unfold endpointLeg
  apply (Nat.floor_eq_iff (by linarith [v.2,Nat.cast_nonneg (α:=ℝ) j])).mpr
  constructor <;> linarith [v.1,v.2]

theorem slab_ray_reverse (ν a : ℝ) (s : Bool) {x : PacketPoint} (hx : x ∈ bulkRegular) :
    let y := slabRay ν s a x
    rayCount ν (!s) a y=rayCount ν s a x ∧ slabRay ν (!s) a y=x ∧
      rayEnergy ν (!s) a y=rayEnergy ν s a x := by
  rcases x with ⟨X,w,y,z⟩
  obtain ⟨k,_,e⟩ := AddCircle.eq_coe_Ico w
  subst w
  have hk := hx.2
  have t := normal_carrier (n:=1) (Fin.last 1) k
  simp only [Fin.val_last,Nat.cast_one,one_mul] at t
  change (fourier 1 (k:WaveCircle)).im≠0 at hk
  rw [t,Complex.exp_ofReal_mul_I_im] at hk
  let d := limitingNormalMass ν y z
  let j := endpointLeg d X s k a
  let Y := rayPosition d X a s k j
  let K := (-1:ℝ)^j*k
  have q : slabRay ν s a (X,(k:WaveCircle),y,z)=(Y,(K:WaveCircle),y,z) := by
    rw [slabRay,ray_count_coe,ray_leg_coe]
    rfl
  have r : endpointLeg d Y (!s) K a=j := reverse_count d X a s hk hx.1 j
  have b : (-1:ℝ)^j*K=k := by
    unfold K
    rcases neg_one_pow_eq_or ℝ j with h|h <;> simp [h]
  have v : wallReflectivity d K=wallReflectivity d k := by
    unfold K
    rcases neg_one_pow_eq_or ℝ j with h|h <;> simp [h,wallReflectivity,bandFrequency]
  rw [q]
  dsimp only
  rw [slabRay,ray_count_coe,ray_count_coe,ray_leg_coe,ray_energy_coe,ray_energy_coe]
  change endpointLeg d Y (!s) K a=j ∧
    rayEndpoint d Y a (!s) K (endpointLeg d Y (!s) K a) y z=(X,(k:WaveCircle),y,z) ∧
    wallReflectivity d K ^ endpointLeg d Y (!s) K a=wallReflectivity d k ^ j
  rw [r,rayEndpoint,show rayPosition d Y a (!s) K j=X from return_position d X a s hk j,b,v]
  exact ⟨rfl,rfl,rfl⟩

theorem slab_ray_bounds (p : 0<ν) (ha : 0≤a) (s : Bool) {x : PacketPoint}
    (hx : x ∈ bulkRegular) :
    (slabRay ν s a x).1 ∈ Icc (0:ℝ) 1 ∧ rayEnergy ν s a x ∈ Icc (0:ℝ) 1 := by
  rcases x with ⟨X,w,y,z⟩
  obtain ⟨k,_,e⟩ := AddCircle.eq_coe_Ico w
  subst w
  have hk := hx.2
  have t := normal_carrier (n:=1) (Fin.last 1) k
  simp only [Fin.val_last,Nat.cast_one,one_mul] at t
  change (fourier 1 (k:WaveCircle)).im≠0 at hk
  rw [t,Complex.exp_ofReal_mul_I_im] at hk
  rw [slabRay,ray_count_coe,ray_leg_coe,ray_energy_coe]
  have hd := limit_mass_positive p y z
  have v := endpoint_gap hd hk hx.1 s ha
  have r := wall_reflectivity_nonneg (limitingNormalMass ν y z) k
  refine ⟨?_,pow_nonneg r _,pow_le_one₀ r (wall_reflectivity_lt_one hd hk).le⟩
  simp only [rayEndpoint,rayPosition]
  unfold firstSpan
  split
  · exact ⟨sub_nonneg.mpr v.2,sub_le_self _ v.1.le⟩
  · exact ⟨v.1.le,v.2⟩

end
end SlabHeat3D
