import SlabHeat3D.Crossing232Tests
namespace SlabHeat3D
open Finset MeasureTheory Set Filter
open scoped NNReal ENNReal Real Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 8192

open PacketTopology
variable {ν ℓ T : ℝ} (p : 0<ν) (hl : 0<ℓ)
local notation "ρ" => cellLaw.prod waveLaw
local notation "μ(" x ")" => Measure.restrict (volume : Measure ℝ) (Ioc 0 x)

variable {k : ℝ} (y z : WaveCircle) (hk : Real.sin k≠0)
local notation "w" => ((k:WaveCircle),y,z)
local notation "D" => limitingNormalMass ν y z
local notation "b" => firstWall true k
local notation "v" => normalTravel D k
local notation "R" => wallReflectivity D k
local notation "X" => (if b then (1:ℝ) else 0)
local notation "c" => (v/ℓ)

include hk hl p in
/-- R25 (232) at an outgoing wall, retaining hits exactly at the
terminal time in the convention of zeroCollisionStep. -/
theorem wall232 (ht : 0≤T) :
    freeExit ν ℓ (T,w) =
      -(∑ i ∈ Finset.range ⌊c*T⌋₊,amp232 b R i*(1-(R:ℂ))/2) := by
  have hv := normal_travel_pos (limit_mass_positive p y z) hk
  have cut (i : ℕ) : ℓ*impactTime D X false k i ≤ T ↔ i<⌊c*T⌋₊ := by
    rw [impactTime,(leg_span232 hk).2,←le_div_iff₀' hl,div_le_iff₀ hv,
      ←Nat.succ_le_iff, Nat.le_floor_iff (mul_nonneg (div_pos hv hl).le ht),Nat.cast_succ]
    rw [show T/ℓ*v=c*T by ring,add_comm]
  simp only [freeExit,zeroCollisionStep,exitPoint,exit_side_coe,mul_div_cancel_left₀ _ hl.ne',
    face_read_ray,if_neg hk]
  rw [rayRead,tsum_eq_sum (s:=Finset.range ⌊c*T⌋₊),←sum_neg_distrib]
  · refine sum_congr rfl (fun i hi => ?_)
    rw [hitBy,if_pos ((cut i).mpr (mem_range.mp hi)),mul_one,hitMass,(leg_span232 hk).1,
      image_flip232,flip232,amp232]
    push_cast
    ring
  · intro i hi
    rw [hitBy,if_neg (mt (cut i).mp (mt mem_range.mpr hi)),mul_zero]

include hk hl in
theorem exit_legs232 (ht : 0≤T) :
    let j := ⌊c*T⌋₊
    rayEnergy ν false (max (T/ℓ) 0) (exitPoint w)=R^j ∧
    slabRay ν false (max (T/ℓ) 0) (exitPoint w)=
      (firstSpan (!(imageWall b j)) (1+j-c*T),(((-1:ℝ)^j*k:ℝ):WaveCircle),y,z) := by
  have e : endpointLeg D X false k (T/ℓ)=⌊c*T⌋₊ := by
    rw [endpointLeg,(leg_span232 hk).2,add_sub_cancel_right,show v*(T/ℓ)=c*T by ring]
  simp only [max_eq_left (div_nonneg ht hl.le),exitPoint,exit_side_coe,
    ray_energy_coe,slabRay,ray_count_coe,ray_leg_coe,e,rayEndpoint,rayPosition,rayGap,
    true_and,(leg_span232 hk).1,image_flip232,show v*(T/ℓ)=c*T by ring]
  rw [←(leg_span232 hk).1,(leg_span232 hk).2]

end
end SlabHeat3D
