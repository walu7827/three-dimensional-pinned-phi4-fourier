import SlabHeat3D.CarrierInversion
import SlabHeat3D.PacketRowError
namespace SlabHeat3D
open Finset MeasureTheory Set Filter
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff Real Topology NNReal ENNReal ComplexConjugate SchwartzMap FourierTransform Matrix
variable {n M : ℕ} [NeZero M]
local notation "N" => Fin (n+1)
local notation "I" => Complex.I

/-- Envelope and carrier in R6 after (47). Odd j reverses the argument
of g. The phase and centre both use the actual slab mass. -/
def reflectedProfile (P : FlightData n) (j : ℕ) (t r : ℝ) :=
  flightCarrier P j t r*P.g ((-1:ℝ)^j*(r-flightCenter P j t)/packetWidth n)/
    (Real.sqrt (packetWidth n):ℂ)

def frozenFlight (P : FlightData n) (j l : ℕ) (t r : ℝ) :=
  carrierFactor P.d P.s P.k j l*reflectedProfile P j t r

theorem profile_offset (P : FlightData n) (j : ℕ) (t r : ℝ) :
    (-1:ℝ)^j*(r-flightCenter P j t)/packetWidth n=flightOffset P j t r := by
  have e : ((-1:ℝ)^j)^2=1 := by rw [pow_right_comm]; simp
  rw [flightOffset,flightCenter]
  congr 1
  linear_combination -flightSpeed P.d P.s P.k*t*e

theorem frozen_transform_eq (P : FlightData n) (j l : ℕ) (t r : ℝ) :
    frozenFlight P j l t r=(Real.sqrt (packetWidth n):ℂ)⁻¹*flightCarrier P j t r*
      𝓕 (movingAmplitude P.g P.s P.k j l (P.d,0,0)) (-flightOffset P j t r) := by
  rw [frozen_transform,frozenFlight,reflectedProfile,profile_offset]
  ring

private theorem scale_distance (P : FlightData n) (hn : 0<n) {t T : ℝ} (hT : 0≤T)
    (ht : t ∈ Set.Icc 0 (T*n)) :
    ‖flightScale P t-(P.d,0,0)‖≤(1+T)*((n:ℝ)/packetWidth n^2) := by
  have w := packet_width_pos hn
  have a : (packetWidth n)⁻¹≤(n:ℝ)/packetWidth n^2 := by
    apply (le_div_iff₀ (by positivity)).mpr
    exact (show (packetWidth n)⁻¹*packetWidth n^2=packetWidth n by field_simp).le.trans
      (width_le_layers hn)
  have b : t/packetWidth n^2≤T*((n:ℝ)/packetWidth n^2) := by
    rw [←mul_div_assoc]
    exact div_le_div_of_nonneg_right ht.2 (sq_nonneg _)
  simp only [flightScale,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,sub_zero,sub_self,norm_zero,
    Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr w.le),
    abs_of_nonneg (div_nonneg ht.1 (sq_nonneg _))]
  rw [add_mul,one_mul]
  exact max_le (by positivity) (max_le (a.trans (le_add_of_nonneg_right (by positivity)))
    (b.trans (le_add_of_nonneg_left (by positivity))))

theorem frozen_row_error {a D T : ℝ} (ha : 0<a) (hT : 0≤T)
    (g : 𝓢(ℝ,ℂ)) (hg : HasCompactSupport (fun u : ℝ => (𝓕 g) u))
    (s : Bool) (k : ℝ) (j l : ℕ) :
    ∃ C : ℝ,0≤C ∧ ∀ᶠ n : ℕ in atTop,∀ d ∈ Set.Icc a D,∀ b : ℝ,
      let P : FlightData n := ⟨d,s,k,b,g⟩
      ∀ t ∈ Set.Icc 0 (T*n),∀ r : ℝ,
        ‖flightPacket P j l t r-frozenFlight P j l t r‖≤C*packetRowScale n := by
  obtain ⟨C,hC,e⟩ := moving_transform_difference (D:=D) (T:=T) g hg s k j l ha
  refine ⟨C*(1+T),by positivity,?_⟩
  filter_upwards [flight_scale_box (a:=a) (D:=D) hT,eventually_gt_atTop 0] with n hn np
  intro d hd b P t ht r
  have p : 0<P.d := ha.trans_le hd.1
  have z := e _ (hn.2 P hd t ht) (P.d,0,0) ⟨hd,⟨le_rfl,zero_le_one⟩,le_rfl,hT⟩
    (-flightOffset P j t r)
  rw [moving_packet_eq p,frozen_transform_eq,←mul_sub,norm_mul,norm_mul,flight_carrier_norm,
    norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),mul_one]
  exact (mul_le_mul_of_nonneg_left (z.trans (mul_le_mul_of_nonneg_left
    (scale_distance P np hT ht) hC)) (inv_nonneg.mpr (Real.sqrt_nonneg _))).trans_eq
    (by unfold packetRowScale; ring)

end
end SlabHeat3D
