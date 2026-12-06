import SlabHeat3D.FlightScales
namespace SlabHeat3D
open Finset MeasureTheory Set Filter
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff Real Topology NNReal ENNReal ComplexConjugate SchwartzMap FourierTransform Matrix
variable {n M : ℕ} [NeZero M]
local notation "N" => Fin (n+1)
local notation "I" => Complex.I

variable (g : 𝓢(ℝ,ℂ)) (hg : HasCompactSupport (fun u : ℝ => (𝓕 g) u))
    (s : Bool) (k : ℝ)

include hg in
/-- R6 (47) for every physical time up to Tn and every real row, also
covering the ghost rows. The constant is independent of the initial centre. -/
theorem flight_envelope {a D T : ℝ} (ha : 0<a) (hT : 0≤T) (j l m : ℕ) :
    ∃ C : ℝ,0≤C ∧ ∀ᶠ n : ℕ in atTop,∀ d ∈ Icc a D,∀ b : ℝ,
      let P : FlightData n := ⟨d,s,k,b,g⟩
      ∀ t ∈ Icc 0 (T*n),∀ r : ℝ,‖flightPacket P j l t r‖≤
        C/Real.sqrt (packetWidth n)/(1+|r-flightCenter P j t|/packetWidth n)^m := by
  obtain ⟨C,hC,e⟩ := compact_fourier_decay (f:=movingAmplitude g s k j l)
    (flight_box_compact a D T) hg
    (fun _ hv => moving_amplitude_smooth g s k j l (ha.trans_le hv.1.1))
    (fun v _ => moving_amplitude_support g s k j l v) m
  refine ⟨C,hC,?_⟩
  filter_upwards [flight_scale_box (a:=a) (D:=D) hT] with n hn
  intro d hd b P t ht r
  have w := zero_lt_one.trans_le hn.1
  have p : 0<P.d := ha.trans_le hd.1
  have z := e _ (hn.2 P hd t ht) (-flightOffset P j t r)
  rw [abs_neg,flight_offset_abs] at z
  rw [moving_packet_eq p,norm_mul,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _),flight_carrier_norm,mul_one]
  apply (le_div_iff₀ (by positivity)).mpr
  rw [div_eq_mul_inv C,mul_comm C, mul_assoc, mul_comm _ ((1+_)^m)]
  exact mul_le_mul_of_nonneg_left z (by positivity)

/-- A fixed number of neighbouring rows obey the same envelope about r. -/
theorem nearby_envelope {w C r y h H : ℝ} (hw : 1≤w) (hc : 0≤C) (hh : |h|≤H)
    (m : ℕ) :
    C/Real.sqrt w/(1+|r+h-y|/w)^m≤
      (C*(1+H)^m)/Real.sqrt w/(1+|r-y|/w)^m := by
  have p := zero_lt_one.trans_le hw
  have q := (abs_nonneg h).trans hh
  have a : |r-y|≤|r+h-y|+H := by
    have z := abs_sub (r+h-y) h
    rw [show r+h-y-h=r-y by ring] at z
    exact z.trans (by gcongr)
  have e : 1+|r-y|/w≤(1+H)*(1+|r+h-y|/w) := by
    have v := (div_le_div_of_nonneg_right a p.le)
    rw [add_div] at v
    have f : H/w≤H := div_le_self q hw
    nlinarith [mul_nonneg q (div_nonneg (abs_nonneg (r+h-y)) p.le)]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have z := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) e m)
    (div_nonneg hc (Real.sqrt_nonneg w))
  rw [mul_pow] at z
  exact z.trans_eq (by ring)

include hg in
theorem physical_flight_envelope {ν E T H : ℝ} (hν : 0<ν) (hT : 0≤T) (hH : 0≤H)
    (j l m : ℕ) :
    ∃ C : ℝ,0≤C ∧ ∀ᶠ n : ℕ in atTop,∀ (M : ℕ) [NeZero M] (ε : ℝ)
      (he : 0≤ε) (_ : ε≤E) (hs : 3*ε<ν^4) (p : Face M) (b : ℝ),
      let P := slabFlight (n:=n) hν he hs p s k b g
      ∀ t ∈ Icc 0 (T*n),∀ r h : ℝ,|h|≤H → ‖flightPacket P j l t (r+h)‖≤
        C/Real.sqrt (packetWidth n)/(1+|r-flightCenter P j t|/packetWidth n)^m := by
  obtain ⟨C,hC,e⟩ := flight_envelope (D:=ν^2+3*E*(1/ν^2)+8) g hg s k
    (sq_pos_of_pos hν) hT j l m
  refine ⟨C*(1+H)^m,by positivity,?_⟩
  filter_upwards [e,packet_width_top.eventually (eventually_ge_atTop 1)] with n en hw
  intro M inst ε he hb hs p b P t ht r h hh
  exact (en _ (physical_background_interval (n:=n) hν he hb hs p) b t ht (r+h)).trans
    (nearby_envelope hw hC hh m)

end
end SlabHeat3D
