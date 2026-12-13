import SlabHeat3D.Crossing231Ends
import SlabHeat3D.Crossing231Weight
namespace SlabHeat3D
open Finset MeasureTheory Set Filter
open scoped NNReal ENNReal Real Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 8192

open PacketTopology Matrix
open scoped ComplexConjugate SchwartzMap FourierTransform Matrix
variable {ν ℓ X : ℝ} (hν : 0<ν) {m : ℕ → ℕ} [∀ n,NeZero (m n)]
    {ε : ℕ → ℝ} (he : ∀ n,0≤ε n) (hs : ∀ n,3*ε n<ν^4)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (p : ∀ n,Face (m n)) {y z : WaveCircle}
    (hy : Tendsto (fun n => gridAngle (p n).1) atTop (𝓝 y))
    (hz : Tendsto (fun n => gridAngle (p n).2) atTop (𝓝 z))
    (g : 𝓢(ℝ,ℂ)) (hg : HasCompactSupport (fun u : ℝ => (𝓕 g) u))
    (s : Bool) (k : ℝ) (hg1 : (∫ x,‖g x‖^2)=1) (hx : X ∈ Set.Ioo (0:ℝ) 1)
    {b : ∀ n,Fin (n+1)} (hb : Tendsto (fun n : ℕ => ((Fin.val (b n)):ℝ)/n) atTop (𝓝 X))
local notation "U" => (fun n => hartreeEnergyRoot n (m n) hν zero_le_one (he n) (hs n))
local notation "P" => (fun n => slabFlight (n:=n) hν (he n) (hs n) (p n) s k (Fin.val (b n)) g)
local notation "Ω" => (fun n => bandFrequency (slabBulkMass hν (he n) (hs n) n (m n) (p n)) k)
local notation "Z" => (fun n => slabPacket (wrappedWindow g n) ((b n,p n,s),(k:WaveCircle)))
local notation "A" => (fun n => fourier ((Fin.val (b n)):ℤ) (k:WaveCircle))
local notation "D" => limitingNormalMass ν y z
local notation "R" => (fun n => fun i : Site n (m n) => Z n (Sum.inl i))
local notation "Q" => (fun n => qRow229 (U n)⁻¹ *ᵥ Z n)

local notation "W" => (fun n => flightLift (p n) (normalPacket (wrappedWindow g n) (b n) (k:WaveCircle)))
local notation "ω" => bandFrequency D k
local notation "cq" => (energyPolar s false/(ω:ℂ))

include hg1 hx hb in
theorem edge231 :
    Tendsto (fun n => cMass (lo231 (W n))) atTop (𝓝 1) ∧
    Tendsto (fun n => cLength (hi231 (W n)-fourier 1 (k:WaveCircle) • lo231 (W n)))
      atTop (𝓝 0) := by
  refine ⟨?_,squeeze_zero (fun _ => coeff_nonneg _) (fun n => step_bound231 _ _ _)
    (normal_translation g hg1 hx hb 1 (fun _ => (k:WaveCircle)))⟩
  have a := (weight_wave231 p g k hg1 hx hb).pow 2
  have d : 0<(1-X)^2 := pow_pos (sub_pos.mpr hx.2) _
  have r := a.div_const ((1-X)^2)
  simp only [c_length_sq,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_div] at r
  have h : Tendsto (fun n => cMass (W n)-cMass (lo231 (W n))) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n => sub_nonneg.mpr ?_) ?_ r
    · rw [←c_length_sq,←c_length_sq]
      exact pow_le_pow_left₀ (coeff_nonneg _) (lo_bound231 _) _
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [le_div_iff₀ d,mul_comm]
    exact lo_error231 hn _ _
  have e := h.const_sub 1
  rw [sub_zero] at e
  apply e.congr'
  filter_upwards [wrapped_unit g hg1] with n hu
  have u : cLength (W n)=1 := (flight_lift_length _ _).trans (packet_normal_unit hu _ _)
  rw [←c_length_sq (W n),u,one_pow,sub_sub_cancel]

end
end SlabHeat3D
