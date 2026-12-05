import SlabHeat3D.PhysicalReturnLeg
import SlabHeat3D.RoundTripBound
import SlabHeat3D.ReturnCoefficient
namespace SlabHeat3D
open Finset MeasureTheory Set Filter
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff Real Topology NNReal ENNReal ComplexConjugate SchwartzMap FourierTransform Matrix
variable {n M : ℕ} [NeZero M]
local notation "N" => Fin (n+1)
local notation "I" => Complex.I

open PacketTopology
variable {ν ℓ X T : ℝ} (hν : 0<ν) {m : ℕ → ℕ} [∀ n,NeZero (m n)]
    {ε : ℕ → ℝ} (he : ∀ n,0≤ε n) (hs : ∀ n,3*ε n<ν^4)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (p : ∀ n,Face (m n)) {y z : WaveCircle}
    (hy : Tendsto (fun n => gridAngle (p n).1) atTop (𝓝 y))
    (hz : Tendsto (fun n => gridAngle (p n).2) atTop (𝓝 z))
    (g : 𝓢(ℝ,ℂ)) (hg : HasCompactSupport (fun u : ℝ => (𝓕 g) u))
    (s : Bool) {k : ℝ} (hk : Real.sin k≠0)
    {b : ℕ → ℝ} (hx : X ∈ Set.Ioo (0:ℝ) 1) (hb : Tendsto (fun n => b n/n) atTop (𝓝 X))
local notation "unitSpring" => (by norm_num : (0:ℝ)≤1)
local notation "U" => (fun n => hartreeEnergyRoot n (m n) hν unitSpring (he n) (hs n))
local notation "D" => limitingNormalMass ν y z
local notation "P" => (fun n => slabFlight (n:=n) hν (he n) (hs n) (p n) s k (b n) g)
variable {t : ℕ → ℝ} (ht : Tendsto (fun n => t n/n) atTop (𝓝 T))
    (hf : ∀ᶠ n in atTop,0≤t n) (j : ℕ)
    (gap : rayGap (limitingNormalMass ν y z) X T s k j ∈ Set.Ioo (0:ℝ) 1)
local notation "Q" => (fun n => returnFlight (P n) j (t n))
local notation "R" => (wallReflectivity D k)^j
include scale hy hz hb ht hf gap
local notation "v" => (fun n => flightInput (P n) (p n))
local notation "w" => (fun n => slabEvolution (U n) (t n) (v n))
local notation "amp" => (fun n => legAmplitude (P n) j (t n))

omit hb ht hf gap in
include hk in
theorem physical_leg_weight :
    Tendsto (fun n => ‖amp n‖^2) atTop (𝓝 R) := by
  simp_rw [leg_amplitude_norm]
  exact (physical_reflection_limit hν he hs (flight_coupling_limits he scale).1 hy hz s hk j).2

include hx hg hk

/-- Output energy in (49), also used to bound the tail in (50). -/
theorem physical_forward_mass (hn : (∫ x,‖g x‖^2)=1) :
    Tendsto (fun n => cMass (w n)) atTop (𝓝 R) := by
  have a := physical_leg_weight (b:=b) (t:=t) hν he hs scale p hy hz g s hk j
  have l : Tendsto (fun n => ‖amp n‖) atTop (𝓝 (Real.sqrt R)) := by
    simpa only [Real.sqrt_sq (norm_nonneg _)] using a.sqrt
  have r := physical_return_unit hν he hs scale p hy hz g s hb ht hf j gap hn
  have u : Tendsto (fun n => cLength (reflectedEnergy (P n) (p n) j (t n)))
      atTop (𝓝 (Real.sqrt R)) := by
    have z := l.mul r
    rw [mul_one] at z
    exact z.congr (fun n => by rw [←turn_length (reflectedEnergy _ _ _ _),
      turn_reflected_packet,coeff_smul])
  have e := physical_forward_image hν he hs scale p hy hz g hg s hk hx hb ht hf j gap
  have z := (length_difference_limit e u).pow 2
  have pr : 0≤R := ge_of_tendsto' a (fun _ => sq_nonneg _)
  simpa only [c_length_sq,Real.sq_sqrt pr] using z

/-- R6 (49), in the full complex energy space. The slab and observation
time may vary along the original ray. No lower bound on reflection is used. -/
theorem physical_round_trip (hn : (∫ x,‖g x‖^2)=1) :
    Tendsto (fun n => cLength (slabAdjoint (U n) (t n) (w n)-((R:ℝ):ℂ) • v n)) atTop (𝓝 0) := by
  have u : Tendsto (fun n => cLength (v n)) atTop (𝓝 1) := by
    simp_rw [flight_input_length]
    exact open_packet_length g hn hx (packet_center_ratio hb)
  have wlim := physical_forward_mass hν he hs scale p hy hz g hg s hk hx hb ht hf j gap hn
  apply identify_return_coefficient
    (c:=fun n => amp n*legAmplitude (Q n) j (t n)) u wlim
  have a := physical_leg_weight (b:=b) (t:=t) hν he hs scale p hy hz g s hk j
  have l : Tendsto (fun n => ‖amp n‖) atTop (𝓝 (Real.sqrt R)) := by
    simpa only [Real.sqrt_sq (norm_nonneg _)] using a.sqrt
  have f := physical_forward_image hν he hs scale p hy hz g hg s hk hx hb ht hf j gap
  have r := physical_return_image hν he hs scale p hy hz g hg s hk hx hb ht hf j gap
  have z := f.add (l.mul r)
  rw [mul_zero,add_zero] at z
  refine squeeze_zero' (Eventually.of_forall fun _ => coeff_nonneg _) ?_ z
  filter_upwards [hf,eventually_gt_atTop 0] with n tn np
  exact round_trip_bound hν (he n) (hs n) (P n) (p n) np hk j tn

end
end SlabHeat3D
