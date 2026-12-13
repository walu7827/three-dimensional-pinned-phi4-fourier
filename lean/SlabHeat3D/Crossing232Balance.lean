import SlabHeat3D.Crossing232Wall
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

include hk hl in
theorem exit_current232 (ht : 0≤T) :
    exitFlux ν ℓ (current231 ν ∘ turn232) (T,w) / (ℓ:ℂ) =
      exitFactor ν w * leg232 c b R T := by
  have a := exit_legs232 (ν:=ν) hl y z hk ht
  dsimp only at a
  rw [exitFlux,a.1,a.2,Function.comp_apply,leg_current232 _ _ _ _ _ hk,leg232,amp232]
  push_cast
  ring

private theorem weight232 (j : ℕ) (t : ℝ) :
    ((1/2-firstSpan (!(imageWall b j)) (1+j-t):ℝ):ℂ) =
      impactSign (imageWall b j)*((1/2:ℂ)-((t-j:ℝ):ℂ)) := by
  cases imageWall b j <;> simp [firstSpan,impactSign] <;> ring

include hk hl in
theorem exit_storage232 (ht : 0≤T) :
    let j := ⌊c*T⌋₊
    exitFlux ν ℓ (storage231 ∘ turn232) (T,w) =
      exitFactor ν w * (amp232 b R j*((1/2:ℂ)-((c*T-j:ℝ):ℂ))) := by
  have a := exit_legs232 (ν:=ν) hl y z hk ht
  dsimp only at a ⊢
  rw [exitFlux,a.1,a.2,Function.comp_apply]
  simp only [storage231,turn232,weight232,amp232,Complex.ofReal_pow]
  ring

include hk hl p in
/-- Weighted energy along the full free characteristic including its
boundary injections and the cumulative normal current. -/
theorem ray_balance232 (ht : 0≤T) :
    bathDensity ν (freeExit ν ℓ) (T,w) =
      exitFlux ν ℓ (storage231 ∘ turn232) (T,w)+
      ∫ t in Ioc 0 T,exitFlux ν ℓ (current231 ν ∘ turn232) (t,w)/(ℓ:ℂ) := by
  have hv := normal_travel_pos (limit_mass_positive p y z) hk
  have e : (∫ t in Ioc 0 T,exitFlux ν ℓ (current231 ν ∘ turn232) (t,w)/(ℓ:ℂ)) =
      exitFactor ν w*(∫ t in (0:ℝ)..T,leg232 c b R t) := by
    rw [intervalIntegral.integral_of_le ht,←integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t h
    exact exit_current232 hl y z hk h.1.le
  have l := legs232 (div_pos hv hl) b R T ht
  have a := exit_storage232 (ν:=ν) hl y z hk ht
  dsimp only at a l
  rw [e,l,a,bathDensity,wall232 p hl y z hk ht,exit_side_coe,←mul_add,sub_neg_eq_add,
    ←balance232]
  ring

end
end SlabHeat3D
