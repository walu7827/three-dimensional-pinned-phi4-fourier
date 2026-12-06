import SlabHeat3D.UniformPlaneResponse

namespace SlabHeat3D
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology
noncomputable section
variable {n M : ℕ} [NeZero M] {ν g ε : ℝ}

def planeReadingError (n M : ℕ) [NeZero M] (ν g ε : ℝ) (j : Fin n) (T : ℝ≥0) :=
  let P := preparedLaw n M ν g ε
  let X := fun z : PreparedSample n M => microPath ν g ε 0 z
  let V := (∫ z,(recordQ ν g ε T (X z))^2 ∂P)/(2*area M*(T:ℝ))
  let F := (∫ z,(planeHeat g j T (X z))^2 ∂P)/(2*area M*(T:ℝ))
  |deriv (meanPlaneHeat n M ν g ε j T) 0/(area M*(T:ℝ))-V| + |F-V|

def transitStorageConstant (ν g : ℝ) :=
  let C := storageVarianceConstant ν g
  let K := Real.sqrt C+Real.sqrt (2*C)
  (1+(2+K*Real.sqrt 2))*K*Real.sqrt 2

/-- Error for the actual second moment itself, uniformly over every plane
and every transit count s≥1, compared with the same finite slab's bath heat. -/
theorem physical_transit_plane_error (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε) (hε1 : ε≤1) (j : Fin n)
    (s : ℝ≥0) (hs : 1≤(s:ℝ)) :
    planeReadingError n M ν g ε j (n*s)≤transitStorageConstant ν g/Real.sqrt (s:ℝ) := by
  let T : ℝ≥0 := n*s
  let D := area M
  let P := preparedLaw n M ν g ε
  let X := fun z : PreparedSample n M => microPath ν g ε 0 z
  let V := (∫ z,(recordQ ν g ε T (X z))^2 ∂P)/(2*D*(T:ℝ))
  let F := (∫ z,(planeHeat g j T (X z))^2 ∂P)/(2*D*(T:ℝ))
  let J := deriv (meanPlaneHeat n M ν g ε j T) 0/(D*(T:ℝ))
  let r := Real.sqrt (((n:ℝ)+1)/(T:ℝ))
  let C := storageVarianceConstant ν g
  let K := Real.sqrt C+Real.sqrt (2*C)
  have hn := Nat.zero_lt_of_lt j.isLt
  have hn' : (1:ℝ)≤n := by exact_mod_cast hn
  have hn0 : (0:ℝ)<n := by linarith
  have hs0 : (0:ℝ)<s := by linarith
  have hT : (0:ℝ)<T := by change 0<(n:ℝ)*(s:ℝ); positivity
  have hK : 0≤K := by dsimp [K]; positivity
  have hr : r≤Real.sqrt 2/Real.sqrt (s:ℝ) := by
    rw [←Real.sqrt_div (by norm_num : (0:ℝ)≤2)]
    apply Real.sqrt_le_sqrt
    change ((n:ℝ)+1)/((n:ℝ)*s)≤2/(s:ℝ)
    apply (div_le_div_iff₀ (mul_pos hn0 hs0) hs0).mpr
    nlinarith only [mul_nonneg (sub_nonneg.mpr hn') hs0.le]
  have hr2 : r≤Real.sqrt 2 := hr.trans (div_le_self (Real.sqrt_nonneg _) (by simpa using Real.sqrt_le_sqrt hs))
  have h := physical_uniform_plane_storage (M:=M) hν hg hε hε1 j (T:=T) hT
  change |J-V|+|Real.sqrt F-Real.sqrt V|≤K*r at h
  have hv := (physical_net_heat_response (M:=M) hν hg hε hn (T:=T) hT)
  have hv' : V ∈ Icc (0:ℝ) (1/2) := by
    have he : deriv (meanPhysicalHeat n M ν g ε T) 0/(D*(T:ℝ))=V := hv.1
    rw [←he]; exact hv.2
  have hf0 : 0≤F := by
    dsimp [F,D]; apply div_nonneg (integral_nonneg fun _ => sq_nonneg _) (by unfold area; positivity)
  have hv1 : Real.sqrt V≤1 := by simpa using Real.sqrt_le_sqrt (hv'.2.trans (by norm_num : (1/2:ℝ)≤1))
  have hdiff : |Real.sqrt F-Real.sqrt V|≤K*r := (le_add_of_nonneg_left (abs_nonneg _)).trans h
  have hplus : Real.sqrt F+Real.sqrt V≤2+K*Real.sqrt 2 := by
    linarith only [(le_abs_self _).trans hdiff,mul_le_mul_of_nonneg_left hr2 hK,hv1]
  have eq : |F-V|=|Real.sqrt F-Real.sqrt V| *(Real.sqrt F+Real.sqrt V) := by
    conv_lhs => rw [←Real.sq_sqrt hf0,←Real.sq_sqrt hv'.1,sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)),mul_comm]
  change |J-V|+|F-V|≤_
  rw [eq]
  have hprod := mul_le_mul hdiff hplus (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (mul_nonneg hK (Real.sqrt_nonneg _))
  have hm := mul_le_mul_of_nonneg_left hr (by positivity : 0≤(1+(2+K*Real.sqrt 2))*K)
  apply (add_le_add ((le_add_of_nonneg_right (abs_nonneg _)).trans h) hprod).trans
  calc
    _ = ((1+(2+K*Real.sqrt 2))*K)*r := by ring
    _ ≤ _ := hm
    _ = _ := by change _ = ((1+(2+K*Real.sqrt 2))*K*Real.sqrt 2)/_; ring

/-- Finite maximum of the sum of the response and second-moment errors.
Each summand is nonnegative, so conversion to a nonnegative real is exact. -/
def maxPlaneReadingError (n M : ℕ) [NeZero M] (ν g ε : ℝ) (T : ℝ≥0) : ℝ≥0 :=
  Finset.univ.sup fun j : Fin n => (planeReadingError n M ν g ε j T).toNNReal

theorem plane_error_le_max (ν g ε : ℝ) (j : Fin n) (T : ℝ≥0) :
    planeReadingError n M ν g ε j T≤(maxPlaneReadingError n M ν g ε T : ℝ) :=
  Real.toNNReal_le_iff_le_coe.mp (Finset.le_sup (f:=fun i : Fin n => (planeReadingError n M ν g ε i T).toNNReal) (Finset.mem_univ j))

theorem physical_max_transit_error (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε) (hε1 : ε≤1)
    (s : ℝ≥0) (hs : 1≤(s:ℝ)) :
    (maxPlaneReadingError n M ν g ε (n*s) : ℝ)≤transitStorageConstant ν g/Real.sqrt (s:ℝ) := by
  have h0 : 0≤transitStorageConstant ν g/Real.sqrt (s:ℝ) := by unfold transitStorageConstant; positivity
  change maxPlaneReadingError n M ν g ε (n*s)≤(⟨_,h0⟩ : ℝ≥0)
  exact Finset.sup_le (fun j _ => Real.toNNReal_le_iff_le_coe.mpr (physical_transit_plane_error hν hg hε hε1 j s hs))

/-- Even with a changing slab, the maximum difference from its own bath
reading vanishes as the number of transits tends to infinity. This compares
observables and makes no identification of the limiting conductance. -/
theorem physical_growing_record_plane_agreement {ι : Type*} (l : Filter ι) (nn mm : ι → ℕ)
    [∀ i, NeZero (mm i)] (nonlin : ι → ℝ) (s : ι → ℝ≥0) (hν : 0<ν) (hg : 0≤g)
    (he : ∀ᶠ i in l, nonlin i ∈ Icc (0:ℝ) 1) (hs : Tendsto (fun i => (s i : ℝ)) l atTop) :
    Tendsto (fun i => (maxPlaneReadingError (nn i) (mm i) ν g (nonlin i) (nn i*s i) : ℝ)) l (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall (fun _ => NNReal.coe_nonneg _)) _
    (tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hs) :
      Tendsto (fun i => transitStorageConstant ν g/Real.sqrt (s i : ℝ)) l (𝓝 0))
  filter_upwards [he,hs.eventually_ge_atTop 1] with i hi hsi
  exact physical_max_transit_error hν hg hi.1 hi.2 (s i) hsi

end
end SlabHeat3D
