import SlabHeat3D.FlightLayerCost
namespace SlabHeat3D
open Finset MeasureTheory Set Filter
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff Real Topology NNReal ENNReal ComplexConjugate SchwartzMap FourierTransform Matrix
variable {n M : ℕ} [NeZero M]
local notation "N" => Fin (n+1)
local notation "I" => Complex.I

variable {ν E T : ℝ} (hν : 0<ν) (hE : 3*E<ν^4) (hT : 0≤T)
    (g : 𝓢(ℝ,ℂ)) (hg : HasCompactSupport (fun u : ℝ => (𝓕 g) u))
    (s : Bool) {k : ℝ} (hk : Real.sin k≠0)

include hE hT hg hk in
/-- R6 (48) on every sufficiently large slab. Integrate in microscopic
time and take the Euclidean norm over the original sites. -/
theorem physical_layer_integral (j : ℕ) :
    ∃ C : ℝ,0≤C ∧ ∀ᶠ n : ℕ in atTop,∀ (M : ℕ) [NeZero M] (ε : ℝ)
      (he : 0≤ε) (_ : ε≤E) (hs : 3*ε<ν^4) (p : Face M) (b : ℝ),
      let P := slabFlight (n:=n) hν he hs p s k b g
      let V := openLayerContrast hν he hs n M
      IntegrableOn (fun t => cLength (flightLayerSource P p V j t)) (Set.Icc 0 (T*n)) ∧
      (∫ t in Set.Icc 0 (T*n),cLength (flightLayerSource P p V j t))≤C*ε*Real.sqrt (packetWidth n) := by
  obtain ⟨H,hH,a⟩ := open_layer_total_mass hν hE
  obtain ⟨B,hB,e⟩ := physical_flight_envelope (E:=E) g hg s k hν hT le_rfl j 0 2
  let D := ν^2+3*E*(1/ν^2)+8
  refine ⟨H*(B*π*Real.sqrt (D+4)/|Real.sin k|),by positivity,?_⟩
  filter_upwards [e,eventually_gt_atTop 0] with n en hn
  intro M inst ε he hb hs p b P V
  have d := slab_flight_pos (n:=n) hν he hs p s k b g
  have u : P.d≤D := (physical_background_interval (n:=n) hν he hb hs p).2
  refine ⟨(flight_layer_cont d hg p V j).integrableOn_Icc,?_⟩
  have h (t : ℝ) (ht : t ∈ Set.Icc 0 (T*n)) (r : ℝ) :=
    en M ε he hb hs p b t ht r 0 (le_of_eq (abs_zero))
  simp only [add_zero] at h
  apply (flight_layer_cost d hg hn p V j hB u hk h).trans
  change (∑ l : Fin (n+1),‖V l.val‖)*(B*π*Real.sqrt (D+4)/|Real.sin k| * _ )≤_
  exact (mul_le_mul_of_nonneg_right (a n M ε he hb hs) (by positivity :
    0≤B*π*Real.sqrt (D+4)/|Real.sin k| * Real.sqrt (packetWidth n))).trans_eq (by ring)

theorem flight_coupling_limits {ε : ℕ → ℝ} {ℓ : ℝ} (he : ∀ n,0≤ε n)
    (h : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ)) :
    Tendsto ε atTop (𝓝 0) ∧
      Tendsto (fun n => ε n*Real.sqrt (packetWidth n)) atTop (𝓝 0) := by
  have a := (h.div_atTop (tendsto_natCast_atTop_atTop (R:=ℝ))).sqrt
  have b := (h.mul (packet_relative_width.mul packet_layers_ratio)).sqrt
  rw [Real.sqrt_zero] at a
  rw [zero_mul,mul_zero,Real.sqrt_zero] at b
  constructor
  · apply a.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    have z : (n:ℝ)≠0 := by positivity
    rw [mul_comm,mul_div_cancel_right₀ _ z,Real.sqrt_sq (he n)]
  · apply b.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    have z : (n:ℝ)≠0 := by positivity
    rw [show (n:ℝ)*ε n^2*(packetWidth n/((n:ℝ)+1)*(((n:ℝ)+1)/n))=ε n^2*packetWidth n by
      field_simp,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (he n)]

include hT hg hk in
theorem physical_layer_vanishes {m : ℕ → ℕ} [∀ n,NeZero (m n)] {ε : ℕ → ℝ} {ℓ : ℝ}
    (he : ∀ n,0≤ε n) (hs : ∀ n,3*ε n<ν^4)
    (h : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (p : ∀ n,Face (m n)) (b : ℕ → ℝ) (j : ℕ) :
    Tendsto (fun n =>
      let P := slabFlight (n:=n) hν (he n) (hs n) (p n) s k (b n) g
      let V := openLayerContrast hν (he n) (hs n) n (m n)
      ∫ t in Set.Icc 0 (T*n),cLength (flightLayerSource P (p n) V j t)) atTop (𝓝 0) := by
  have hp := pow_pos hν 4
  have e : 3*(ν^4/6)<ν^4 := by linarith
  obtain ⟨C,_,a⟩ := physical_layer_integral hν e hT g hg s hk j
  obtain ⟨u,v⟩ := flight_coupling_limits he h
  have z := v.const_mul C
  rw [mul_zero] at z
  refine squeeze_zero' (Eventually.of_forall fun n => integral_nonneg (fun _ => Real.sqrt_nonneg _)) ?_ z
  filter_upwards [a,u.eventually (gt_mem_nhds (by positivity : 0<ν^4/6))] with n hn en
  rw [←mul_assoc]
  exact (hn (m n) (ε n) (he n) (le_of_lt en) (hs n) (p n) (b n)).2

end
end SlabHeat3D
