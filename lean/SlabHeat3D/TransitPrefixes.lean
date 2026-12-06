import SlabHeat3D.TransitTriangle
import SlabHeat3D.TerminalPairBound
import SlabHeat3D.StorageWindow

namespace SlabHeat3D
open MeasureTheory ProbabilityTheory Filter Set Function
open scoped NNReal BigOperators Topology
noncomputable section
variable {n M : ℕ} [NeZero M]

/-- The signed original source propagated against a terminal observable at
r transit times. -/
def transitLag (ν g ε : ℝ) (f : Phase n M → ℝ) (r : ℝ) :=
  ∫ x,transitSource x*equilibriumTransition ν g ε ((n:ℝ)*r) f x ∂gibbs n M ν g ε

private theorem holder_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f g : Ω → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |∫ x,f x*g x ∂μ|≤Real.sqrt (∫ x,f x^2 ∂μ)*Real.sqrt (∫ x,g x^2 ∂μ) := by
  apply (norm_integral_le_integral_norm (μ:=μ) (fun x => f x*g x)).trans
  have h := integral_mul_norm_le_Lp_mul_Lq (μ:=μ) Real.HolderConjugate.two_two
    (f:=f) (g:=g) (by simpa using hf) (by simpa using hg)
  simpa only [Real.norm_eq_abs,abs_mul,Real.rpow_two,sq_abs,Real.sqrt_eq_rpow,one_div] using h

variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε)
include hν hg hε
local notation "G" => gibbs n M ν g ε
local notation "P" => preparedLaw n M ν g ε

/-- The initial source and the endpoint are evaluated on the *same* genuine trajectory. -/
theorem physical_transit_lag_sample (hn : 0<n) {f : Phase n M → ℝ} (h2 : MemLp f 2 G) (r : ℝ) :
    transitLag ν g ε f r = Real.sqrt ((n:ℝ)/area M) *
      ∫ z : PreparedSample n M,equilibriumSourceAt ν g ε 0 z*f (microPath ν g ε 0 z ((n:ℝ)*r)) ∂P := by
  rw [equilibrium_source_transition_pairing hν hg hε hn _ f h2]
  unfold transitLag transitSource
  simp_rw [mul_assoc]; rw [integral_const_mul]

theorem physical_transit_lag_control (hn : 0<n) {f : Phase n M → ℝ} (hm : Measurable f) (h2 : MemLp f 2 G) :
    Measurable (transitLag ν g ε f) ∧ ∃ K : ℝ, ∀ r, |transitLag ν g ε f r|≤K := by
  letI := prepared_probability (n:=n) (M:=M) hν hg hε
  let A := equilibriumSourceAt (n:=n) (M:=M) ν g ε 0
  let X := fun (r : ℝ) (z : PreparedSample n M) => microPath ν g ε 0 z ((n:ℝ)*r)
  have hj : Measurable (uncurry X) := by
    apply measurable_uncurry_of_continuous_of_measurable
    · intro z; exact ((preparedState_continuous hν hg hε 0 z).comp continuous_real_toNNReal).comp (continuous_const.mul continuous_id)
    · intro r; exact microPath_measurable_at hν hg hε 0 _
  have ha : Measurable A := sigma_phase_continuous.measurable.comp (microPath_measurable_at hν hg hε 0 0)
  have hv (r) : MeasurePreserving (X r) P G := equilibrium_state_measurePreserving hν hg hε hn _
  have eq := funext (physical_transit_lag_sample hν hg hε hn h2)
  constructor
  · rw [eq]
    exact measurable_const.mul (((ha.comp measurable_snd).mul (hm.comp hj)).stronglyMeasurable.integral_prod_right'.measurable)
  · let c := Real.sqrt ((n:ℝ)/area M)
    refine ⟨c*(Real.sqrt (∫ z,A z^2 ∂P)*Real.sqrt (∫ x,f x^2 ∂G)),?_⟩
    intro r; rw [physical_transit_lag_sample hν hg hε hn h2,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    have hh := holder_sq (equilibrium_source_memLp hν hg hε hn 0) (h2.comp_measurePreserving (hv r))
    have he := (show HasLaw (X r) G P from ⟨(hv r).measurable.aemeasurable,(hv r).map_eq⟩).integral_comp ((hm.pow_const 2).aestronglyMeasurable)
    change (∫ z,(f (X r z))^2 ∂P)=∫ x,f x^2 ∂G at he
    change _≤Real.sqrt (∫ z,A z^2 ∂P)*Real.sqrt (∫ z,(f (X r z))^2 ∂P) at hh
    rwa [he] at hh

/-- Exact transit scaling of the endpoint-source estimate. The constant does
not depend on the slab, its area, its pinning parameters or the time. -/
theorem physical_transit_prefix_bound (hn : 0<n) {f : Phase n M → ℝ} (hm : Measurable f) (h2 : MemLp f 2 G)
    (s : ℝ≥0) : |∫ r in (0:ℝ)..s,transitLag ν g ε f r|≤Real.sqrt (s:ℝ)*Real.sqrt (∫ x,f x^2 ∂G) := by
  rcases eq_or_lt_of_le s.coe_nonneg with h|hs
  · rw [←h]; simp
  let T : ℝ≥0 := n*s
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  have hA : 0<area M := by unfold area; have := NeZero.pos M; positivity
  have hT : 0<T := mul_pos (by exact_mod_cast hn) hs
  let C := fun u => ∫ x,sigma x.2*equilibriumTransition ν g ε u f x ∂G
  let c := Real.sqrt ((n:ℝ)/area M)
  have hc : 0≤c := Real.sqrt_nonneg _
  have lag (r) : transitLag ν g ε f r=c*C ((n:ℝ)*r) := by
    unfold transitLag transitSource C; simp_rw [mul_assoc]; rw [integral_const_mul]
  have scale : (∫ r in (0:ℝ)..s,C ((n:ℝ)*r))=(n:ℝ)⁻¹*(∫ u in (0:ℝ)..T,C u) := by
    simpa only [smul_eq_mul,mul_zero,T,NNReal.coe_mul,NNReal.coe_natCast] using
      intervalIntegral.integral_comp_mul_left (a:=0) (b:=(s:ℝ)) C hn'.ne'
  obtain ⟨H,_,hmH,_,hH,he⟩ := equilibrium_integrated_adjoint_source (M:=M) hν hg hε hn (T:=T) hT
  have hb := (holder_sq hmH h2).trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hH) (Real.sqrt_nonneg _))
  rw [he f hm h2] at hb
  change |∫ u in (0:ℝ)..T,C u|≤_ at hb
  simp_rw [lag]; rw [intervalIntegral.integral_const_mul,scale,abs_mul,abs_mul,abs_of_nonneg hc,abs_of_nonneg (inv_nonneg.mpr hn'.le)]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hn'.le)) hc).trans_eq
  have scalar : c*Real.sqrt ((T:ℝ)*area M)=(n:ℝ)*Real.sqrt (s:ℝ) := by
    rw [show c=Real.sqrt ((n:ℝ)/area M) from rfl,←Real.sqrt_mul (by positivity)]
    rw [show (n:ℝ)/area M*((T:ℝ)*area M)=(n:ℝ)^2*(s:ℝ) by change (n:ℝ)/area M*(((n:ℝ)*(s:ℝ))*area M)=(n:ℝ)^2*(s:ℝ); field_simp [hA.ne'],
      Real.sqrt_mul (by positivity),Real.sqrt_sq hn'.le]
  calc
    _ = (c*Real.sqrt ((T:ℝ)*area M))*(n:ℝ)⁻¹*Real.sqrt (∫ x,f x^2 ∂G) := by ring
    _ = _ := by rw [scalar]; field_simp

end
end SlabHeat3D
