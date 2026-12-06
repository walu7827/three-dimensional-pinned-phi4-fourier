import SlabHeat3D.FlightLayerMass
import SlabHeat3D.FlightEnvelope
import SlabHeat3D.FlightTimeIntegral
namespace SlabHeat3D
open Finset MeasureTheory Set Filter
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff Real Topology NNReal ENNReal ComplexConjugate SchwartzMap FourierTransform Matrix
variable {n M : ℕ} [NeZero M]
local notation "N" => Fin (n+1)
local notation "I" => Complex.I

/-- The full layer forcing for image j, in original site coordinates. -/
def flightLayerSource (P : FlightData n) (p : Face M) (V : ℕ → ℂ) (j : ℕ) (t : ℝ) :=
  flightLift p (fun l : N => V l.val*flightPacket P j 0 t l.val)

variable {P : FlightData n} (hd : 0<P.d)
    (hg : HasCompactSupport (fun u : ℝ => (𝓕 P.g) u))

include hd hg in
theorem flight_packet_cont (j l : ℕ) (r : ℝ) :
    Continuous (fun t => flightPacket P j l t r) :=
  continuous_iff_continuousAt.mpr fun t => (flight_packet_deriv hd hg j l t r).continuousAt

include hd hg in
theorem flight_layer_cont (p : Face M) (V : ℕ → ℂ) (j : ℕ) :
    Continuous (fun t => cLength (flightLayerSource P p V j t)) := by
  unfold cLength cMass flightLayerSource flightLift
  apply Continuous.sqrt
  apply continuous_finset_sum
  intro i _
  exact (((continuous_const.mul (flight_packet_cont hd hg j 0 _)).mul continuous_const).norm).pow 2

theorem image_speed_abs (P : FlightData n) (j : ℕ) :
    |(-1:ℝ)^j*flightSpeed P.d P.s P.k|=|Real.sin P.k|/|bandFrequency P.d P.k| := by
  have e : |waveSign P.s|=1 := by cases P.s <;> simp [waveSign]
  simp only [flightSpeed,abs_mul,abs_pow,abs_neg,abs_one,one_pow,e,one_mul,abs_div]

include hd hg in
/-- Sum over all physical layers *after* integrating each moving packet.
The normal speed has either sign and the transverse plane wave has norm one. -/
theorem flight_layer_cost (hn : 0<n) (p : Face M) (V : ℕ → ℂ) (j : ℕ)
    {C B D : ℝ} (hc : 0≤C) (hD : P.d≤D) (hk : Real.sin P.k≠0)
    (h : ∀ t ∈ Set.Icc 0 B,∀ r : ℝ,‖flightPacket P j 0 t r‖≤
      C/Real.sqrt (packetWidth n)/(1+|r-flightCenter P j t|/packetWidth n)^2) :
    (∫ t in Set.Icc 0 B,cLength (flightLayerSource P p V j t))≤
      (∑ l : N,‖V l.val‖)*(C*π*Real.sqrt (D+4)/|Real.sin P.k| *Real.sqrt (packetWidth n)) := by
  have w := packet_width_pos hn
  have freq := band_frequency_pos hd P.k
  have b : bandFrequency P.d P.k≤Real.sqrt (D+4) := by
    unfold bandFrequency
    apply Real.sqrt_le_sqrt
    linarith [Real.neg_one_le_cos P.k]
  let v := (-1:ℝ)^j*flightSpeed P.d P.s P.k
  have a : |v|=|Real.sin P.k|/bandFrequency P.d P.k := by
    rw [←abs_of_pos freq,←image_speed_abs P j]
  have hv : v≠0 := abs_pos.mp (a.symm ▸ div_pos (abs_pos.mpr hk) freq)
  have row (r : ℝ) : (∫ t in Set.Icc 0 B,‖flightPacket P j 0 t r‖)≤
      C*π*Real.sqrt (D+4)/|Real.sin P.k| *Real.sqrt (packetWidth n) := by
    have e : ∀ t ∈ Set.Icc 0 B,‖flightPacket P j 0 t r‖≤C/Real.sqrt (packetWidth n)/
        (1+|r-imageCenter n P.wall P.b j-v*t|/packetWidth n)^2 := by
      intro t ht
      rw [sub_sub]
      exact h t ht r
    apply (moving_row_integral hc w hv e).trans
    rw [a,div_div_eq_mul_div]
    gcongr
  let f := fun (l : N) (t : ℝ) => ‖V l.val‖*‖flightPacket P j 0 t l.val‖
  have fi (l : N) : IntegrableOn (f l) (Set.Icc 0 B) :=
    (continuous_const.mul (flight_packet_cont hd hg j 0 _).norm).integrableOn_Icc
  calc
    _ ≤ ∫ t in Set.Icc 0 B,∑ l : N,f l t := by
      apply integral_mono (flight_layer_cont hd hg p V j).integrableOn_Icc
        (integrable_finset_sum _ fun l _ => fi l)
      intro t
      simpa only [norm_mul] using
        flight_lift_length_le p (fun l : N => V l.val*flightPacket P j 0 t l.val)
    _ ≤ _ := by
      rw [integral_finset_sum _ (fun l _ => fi l),sum_mul]
      apply sum_le_sum
      intro l _
      unfold f
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (row _) (norm_nonneg _)

end
end SlabHeat3D
