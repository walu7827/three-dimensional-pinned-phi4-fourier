import SlabHeat3D.MovingPhase
import SlabHeat3D.MovingFourier
namespace SlabHeat3D
open Finset MeasureTheory Set Filter
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff Real Topology NNReal ENNReal ComplexConjugate SchwartzMap FourierTransform Matrix
variable {n M : ℕ} [NeZero M]
local notation "N" => Fin (n+1)
local notation "I" => Complex.I

/-- The parameter box includes zero inverse width and zero scaled time. -/
def flightBox (a D T : ℝ) : Set FlightScale :=
  Set.Icc a D ×ˢ Set.Icc 0 1 ×ˢ Set.Icc 0 T

theorem flight_box_compact (a D T : ℝ) : IsCompact (flightBox a D T) :=
  isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)

theorem flight_scale_small :
    Tendsto (fun n : ℕ => (n:ℝ)/packetWidth n^2) atTop (𝓝 0) := by
  refine squeeze_zero (fun n => by positivity) (fun n =>
    div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (sq_nonneg _)) packet_mesh_cost

theorem flight_scale_box {a D T : ℝ} (hT : 0≤T) :
    ∀ᶠ n : ℕ in atTop,1≤packetWidth n ∧
      ∀ P : FlightData n,P.d ∈ Set.Icc a D → ∀ t ∈ Set.Icc 0 (T*n),flightScale P t ∈ flightBox a D T := by
  filter_upwards [packet_width_top.eventually (eventually_ge_atTop 1),
    flight_scale_small.eventually (gt_mem_nhds zero_lt_one)] with n hw hn
  have w := zero_lt_one.trans_le hw
  refine ⟨hw,fun P hp t ht => ⟨hp,⟨inv_nonneg.mpr w.le,inv_le_one_of_one_le₀ hw⟩,
    div_nonneg ht.1 (sq_nonneg _),?_⟩⟩
  change t/packetWidth n^2≤T
  refine (div_le_div_of_nonneg_right ht.2 (sq_nonneg _)).trans ?_
  rw [mul_div_assoc]
  exact mul_le_of_le_one_right hT (le_of_lt hn)

/-- The phase left after subtracting the constant and the group velocity. -/
def residualPhase (P : FlightData n) (t u : ℝ) :=
  -waveSign P.s*t*(bandFrequency P.d (flightAngle P u)-bandFrequency P.d P.k-
    (Real.sin P.k/bandFrequency P.d P.k)*(flightAngle P u-P.k))

theorem residual_phase_eq {P : FlightData n} (hd : 0<P.d) (t : ℝ) :
    residualPhase P t=fun u => (t/packetWidth n^2)*phaseShape P.s P.k (flightScale P t) u := by
  funext u
  rw [residualPhase,phaseShape,scaled_angle_eq,flight_taylor hd P.k (flightAngle P u)]
  simp only [flightScale,flightAngle,div_eq_mul_inv]
  ring

/-- R6 before (47). Every fixed frequency derivative, including order zero,
is O(n/w²) on the original Fourier support throughout the time window. -/
theorem residual_phase_bound {a D T : ℝ} (ha : 0<a) (hT : 0≤T)
    (g : 𝓢(ℝ,ℂ)) (hg : HasCompactSupport (fun u : ℝ => (𝓕 g) u))
    (s : Bool) (k : ℝ) (m : ℕ) :
    ∃ C : ℝ,0≤C ∧ ∀ᶠ n : ℕ in atTop,∀ d ∈ Set.Icc a D,∀ b : ℝ,∀ t ∈ Set.Icc 0 (T*n),
      ∀ u ∈ tsupport (fun y : ℝ => (𝓕 g) y),
      ‖iteratedDeriv m (residualPhase (n:=n) ⟨d,s,k,b,g⟩ t) u‖≤C*((n:ℝ)/packetWidth n^2) := by
  obtain ⟨B,hB,e⟩ := frequency_derivative_bound (f:=phaseShape s k) (flight_box_compact a D T)
    hg (fun v hv u _ => phase_shape_smooth s k (ha.trans_le hv.1.1) u) m
  refine ⟨T*B,mul_nonneg hT hB,?_⟩
  filter_upwards [flight_scale_box (a:=a) (D:=D) hT] with n hn
  intro d hd b t ht u hu
  let P : FlightData n := ⟨d,s,k,b,g⟩
  have z := e _ (hn.2 P hd t ht) u hu
  rw [residual_phase_eq (P:=P) (ha.trans_le hd.1),iteratedDeriv_const_mul_field,norm_mul,
    Real.norm_eq_abs,abs_of_nonneg (div_nonneg ht.1 (sq_nonneg _))]
  exact (mul_le_mul (div_le_div_of_nonneg_right ht.2 (sq_nonneg _)) z
    (norm_nonneg _) (div_nonneg (mul_nonneg hT (Nat.cast_nonneg n)) (sq_nonneg _))).trans_eq (by ring)

end
end SlabHeat3D
