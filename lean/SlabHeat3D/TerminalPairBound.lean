import SlabHeat3D.PlaneFluctuation
import SlabHeat3D.EndpointAdjoint

namespace SlabHeat3D
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ProbabilityTheory
noncomputable section
variable {n M : ℕ} [NeZero M] {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε)
include hν hg hε
local notation "P" => preparedLaw n M ν g ε
local notation "G" => gibbs n M ν g ε

/-- Time reversal and zero equilibrium martingale mean center the integrated
bath source exactly, at each finite horizon. -/
theorem equilibrium_recordS_centered (hn : 0<n) {T : ℝ≥0} (hT : 0<T) :
    (∫ z : PreparedSample n M,recordS T (microPath ν g ε 0 z) ∂P)=0 := by
  let Q := fun z : PreparedSample n M => recordQ ν g ε T (microPath ν g ε 0 z)
  let S := fun z : PreparedSample n M => recordS T (microPath ν g ε 0 z)
  letI := prepared_probability (n:=n) (M:=M) hν hg hε
  have H := equilibrium_heat_fluctuation (M:=M) hν hg hε hn hT
  have hQ : Integrable Q P := H.1.integrable (by norm_num)
  have hS : Integrable S P := H.2.1.integrable (by norm_num)
  have he := (equilibrium_heat_reflection (M:=M) hν hg hε hn hT).integral_eq
  change (∫ z,Q z+S z ∂P)=∫ z,S z-Q z ∂P at he
  have hz := equilibrium_physical_heat_mean (M:=M) hν hg hε hn T
  change (∫ z,Q z+S z ∂P)=0 at hz
  rw [integral_add hQ hS,integral_sub hS hQ] at he
  rw [integral_add hQ hS] at hz
  change (∫ z,S z ∂P)=0; linarith only [he,hz]

omit hν hg hε in
private theorem cs {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f g : Ω → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |∫ x,f x*g x ∂μ|≤Real.sqrt (∫ x,f x^2 ∂μ)*Real.sqrt (∫ x,g x^2 ∂μ) := by
  have h := integral_mul_norm_le_Lp_mul_Lq (μ:=μ) Real.HolderConjugate.two_two
    (f:=f) (g:=g) (by simpa using hf) (by simpa using hg)
  have h' := norm_integral_le_integral_norm (μ:=μ) (fun x => f x*g x)
  simp only [Real.norm_eq_abs,abs_mul] at h'
  apply h'.trans
  simpa only [Real.norm_eq_abs,Real.rpow_two,sq_abs,Real.sqrt_eq_rpow,one_div] using h

/-- The physical terminal pairing sees only centered storage. Its scale is
the square root of area times time times the original Gibbs variance. -/
theorem physical_storage_pairing_bound (j : Fin n) {T : ℝ≥0} (hT : 0<T) :
    |∫ u in (0:ℝ)..T, ∫ x, sigma x.2 * equilibriumTransition ν g ε u
      (planeStorage ν g ε j) x ∂G| ≤
      Real.sqrt ((T:ℝ)*area M)*Real.sqrt (Var[planeStorage ν g ε j;G]) := by
  have hn := Nat.zero_lt_of_lt j.isLt
  let W := planeStorage (M:=M) ν g ε j
  let c := ∫ x,W x ∂G
  let X := preparedState (n:=n) (M:=M) ν g ε 0 T
  let S := fun z : PreparedSample n M => recordS T (microPath ν g ε 0 z)
  let Z := fun z => W (X z)-c
  letI := prepared_probability (n:=n) (M:=M) hν hg hε
  letI := gibbs_probability (n:=n) (M:=M) hν hg hε
  have hW := planeStorage_gibbs_L2 (M:=M) hν hg hε j
  have hm := (planeStorage_continuous (M:=M) ν g ε j).measurable
  have hx := equilibrium_state_measurePreserving (M:=M) hν hg hε hn T
  have hZ : MemLp Z 2 P := (hW.comp_measurePreserving hx).sub (memLp_const c)
  have H := equilibrium_heat_fluctuation (M:=M) hν hg hε hn hT
  have hS : MemLp S 2 P := H.2.1
  have hsum := H.2.2.2.2
  have hsb : (∫ z,S z^2 ∂P) ≤ (T:ℝ)*area M := by
    dsimp only at hsum
    have hq0 : 0≤∫ z : PreparedSample n M,(recordQ ν g ε T (microPath ν g ε 0 z))^2 ∂P := integral_nonneg fun _ => sq_nonneg _
    change _+(∫ z,S z^2 ∂P)=_ at hsum
    linarith only [hsum,hq0]
  have hv : (∫ z,Z z^2 ∂P)=Var[W;G] := by
    rw [variance_eq_integral hm.aemeasurable]
    exact (preparedState_equilibrium_law (M:=M) hn hν hg hε T).integral_comp ((hm.sub measurable_const).pow_const 2).aestronglyMeasurable
  have h0 : (∫ z,S z ∂P)=0 := equilibrium_recordS_centered hν hg hε hn hT
  have center : (∫ z,S z*Z z ∂P)=∫ z,S z*W (X z) ∂P := by
    dsimp only [Z]; simp_rw [mul_sub]
    have hi : Integrable (fun z => S z*W (X z)) P := hS.integrable_mul (hW.comp_measurePreserving hx)
    rw [integral_sub hi ((hS.integrable (by norm_num)).mul_const c),integral_mul_const,h0,zero_mul,sub_zero]
  rw [←equilibrium_terminal_pairing hν hg hε hn T W hm hW]
  change |∫ z,S z*W (X z) ∂P|≤_
  rw [←center]
  exact (cs hS hZ).trans (mul_le_mul (Real.sqrt_le_sqrt hsb) (by rw [hv]) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

end
end SlabHeat3D
