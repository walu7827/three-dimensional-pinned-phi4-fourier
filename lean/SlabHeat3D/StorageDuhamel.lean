import SlabHeat3D.StorageWindow
import SlabHeat3D.SourceWindows

namespace SlabHeat3D
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology
noncomputable section
variable {n M : ℕ} [NeZero M] {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε)
variable (j : Fin n)
include hν hg hε
local notation "P" => preparedLaw n M ν g ε
local notation "G" => gibbs n M ν g ε

/-- Full short-window score on the later-time physical plane storage. -/
theorem storage_prepared_score (hn : 0<n) (u : ℝ≥0) {d : ℝ} (hd : |d|≤2) :
    let f := propagatedStorage (n:=n) (M:=M) ν g ε j d u
    Tendsto (fun t => ((∫ z,f (microPath ν g ε d z t) ∂P)-∫ x,f x ∂G)/t)
      (𝓝[>] (0:ℝ)) (𝓝 (d*∫ x,sigma x.2*f x ∂G)) := by
  let f := propagatedStorage (n:=n) (M:=M) ν g ε j d u
  letI : IsProbabilityMeasure P := prepared_probability hν hg hε
  obtain ⟨C,hC,hf⟩ := conditional_storage_bound (M:=M) hν hg hε j hn u
  obtain ⟨V,hm,hV,hi,h⟩ := short_window_energy (n:=n) (M:=M) hν hg hε (p:=2) (by norm_num)
  have hfM := propagatedStorage_measurable (n:=n) (M:=M) hν hg hε j d u
  have hI {A : PreparedSample n M → Phase n M} (hA : Measurable A) (hb : ∀ z,Real.sqrt (energy ν g ε (A z))≤V z) :
      Integrable (fun z => f (A z)) P := by
    apply (((integrable_const (μ:=P) (1:ℝ)).add hi).const_mul C).mono' (hfM.comp hA).aestronglyMeasurable
    apply ae_of_all; intro z
    apply ((hf (A z) d hd u ⟨u.coe_nonneg,le_rfl⟩).2).trans
    apply mul_le_mul_of_nonneg_left _ hC; apply add_le_add_right
    apply (Real.sqrt_le_iff.mp (hb z)).2.trans
    change V z^2≤Real.exp (2*V z)
    rw [two_mul,Real.exp_add,←sq]
    exact pow_le_pow_left₀ (hV z) (by linarith only [Real.add_one_le_exp (V z)]) 2
  have ht : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Icc (0:ℝ) 1 := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0:ℝ)<1 by norm_num))] with t a b using ⟨le_of_lt a,le_of_lt b⟩
  have hl := (mean_storage_drift_cancellation (M:=M) hν hg hε j hn u hd).add (storage_bathOnly_score (M:=M) hν hg hε j hn u hd)
  simp only [zero_add] at hl
  have he : (∫ x : Phase n M,(d*sigma x.2)*f x ∂G)=d*∫ x,sigma x.2*f x ∂G := by simp_rw [mul_assoc]; rw [integral_const_mul]
  change Tendsto _ _ (𝓝 (∫ x,(d*sigma x.2)*f x ∂G)) at hl
  rw [he] at hl
  apply hl.congr'
  filter_upwards [ht] with t ht
  let X := fun e (z : PreparedSample n M) => microPath ν g ε e z t
  let Y := fun e (z : PreparedSample n M) => bathOnlyState e z t
  have hX (e) (he : |e|≤2) : Integrable (fun z => f (X e z)) P := hI (microPath_measurable_at hν hg hε e t) fun z => (h z e he t ht).1
  have hY (e) (he : |e|≤2) : Integrable (fun z => f (Y e z)) P := hI (bathOnlyState_measurable e t) fun z => (h z e he t ht).2
  have hz : |(0:ℝ)|≤2 := by norm_num
  have h0 := (preparedState_equilibrium_law (M:=M) hn hν hg hε t.toNNReal).integral_comp hfM.aestronglyMeasurable
  change (∫ z,f (X 0 z) ∂P)=_ at h0
  change (∫ z,((f (X d z)-f (Y d z))-(f (X 0 z)-f (Y 0 z)))/t ∂P)+
    ((∫ z,f (Y d z) ∂P)-∫ z,f (Y 0 z) ∂P)/t=((∫ z,f (X d z) ∂P)-∫ x,f x ∂G)/t
  have hdiff e (h : |e|≤2) : Integrable (fun z => f (X e z)-f (Y e z)) P := (hX e h).sub (hY e h)
  rw [integral_div,integral_sub (hdiff d hd) (hdiff 0 hz),
    integral_sub (hX d hd) (hY d hd),integral_sub (hX 0 hz) (hY 0 hz),h0]
  ring

def biasedStorageMean (n M : ℕ) [NeZero M] (ν g ε : ℝ) (j : Fin n) (d t : ℝ) :=
  ∫ z,planeStorage ν g ε j (microPath ν g ε d z t) ∂preparedLaw n M ν g ε

def biasedStorageCorrelation (n M : ℕ) [NeZero M] (ν g ε : ℝ) (j : Fin n) (d t : ℝ) :=
  ∫ z,sigma z.1.2 * planeStorage ν g ε j (microPath ν g ε d z t) ∂preparedLaw n M ν g ε

/-- An L² envelope for the initial bath source and the terminal storage, at all physical
biases and all times in the prescribed interval. -/
theorem physical_mixed_storage_window (hn : 0<n) (T : ℝ≥0) :
    ∃ B : PreparedSample n M → ℝ, MemLp B 2 P ∧ (∀ z,0≤B z) ∧
    ∀ z, |sigma z.1.2|≤B z ∧ ∀ d : ℝ, |d|≤2 → ∀ t ∈ Icc (0:ℝ) T, |planeStorage ν g ε j (microPath ν g ε d z t)|≤B z := by
  obtain ⟨U,hm,hU,hi,h⟩ := physical_sqrt_energy_exponential (n:=n) (M:=M) hν hg hε T (p:=4) (by norm_num)
  let B := fun z => Real.exp (2*U z)
  have hB : MemLp B 2 P := by
    apply (memLp_two_iff_integrable_sq ((hm.const_mul 2).exp.aestronglyMeasurable)).mpr
    apply hi.congr; apply ae_of_all; intro z
    change Real.exp (4*U z)=Real.exp (2*U z)^2
    rw [←Real.exp_nat_mul]; push_cast; congr 1; ring
  refine ⟨B,hB,fun z => (Real.exp_pos _).le,?_⟩
  intro z
  have bnd (d : ℝ) (hd : |d|≤2) (t : ℝ) (ht : t ∈ Icc (0:ℝ) T) :
      energy ν g ε (microPath ν g ε d z t)≤B z := by
    apply (Real.sqrt_le_iff.mp (h z d hd t ht)).2.trans
    change U z^2≤Real.exp (2*U z)
    rw [two_mul,Real.exp_add,←sq]
    exact pow_le_pow_left₀ (hU z) (by linarith only [Real.add_one_le_exp (U z)]) 2
  constructor
  · have hi := bnd 0 (by norm_num) 0 ⟨le_rfl,T.coe_nonneg⟩
    simp only [microPath,Real.toNNReal_zero,preparedState_zero hν hg hε] at hi
    exact (physical_sigma_energy_le hn ν hg hε _).trans hi
  · intro d hd t ht
    have b := bnd d hd t ht
    have a := planeStorage_energy_bound ν hg hε j (microPath ν g ε d z t)
    linarith only [a,b,show 0≤B z from (Real.exp_pos _).le]

private theorem biased_endpoint_storage_integrable (hn : 0<n) {d : ℝ} (hd : |d|≤1) (T : ℝ≥0) :
    Integrable (fun z : PreparedSample n M => planeStorage ν g ε j (preparedState ν g ε d T z)) P := by
  letI := prepared_probability (n:=n) (M:=M) hν hg hε
  obtain ⟨B,hB,_,h⟩ := physical_mixed_storage_window (M:=M) hν hg hε j hn T
  have hm := (planeStorage_continuous (M:=M) ν g ε j).measurable.comp (microPath_measurable_at hν hg hε d T)
  have hi : Integrable (fun z : PreparedSample n M => planeStorage ν g ε j (microPath ν g ε d z T)) P :=
    (hB.integrable (by norm_num)).mono' hm.aestronglyMeasurable (ae_of_all _ fun z =>
      (h z).2 d (hd.trans (by norm_num)) T ⟨T.coe_nonneg,le_rfl⟩)
  simpa only [microPath,Real.toNNReal_coe] using hi

/-- Identify the conditional Gibbs pairing with the original two-time expectation. -/
theorem biasedStorageCorrelation_pairing (hn : 0<n) (u : ℝ≥0) {d : ℝ} (hd : |d|≤2) :
    biasedStorageCorrelation n M ν g ε j d u =
      ∫ x,sigma x.2*propagatedStorage ν g ε j d u x ∂G := by
  obtain ⟨B,hB,h0,h⟩ := physical_mixed_storage_window (M:=M) hν hg hε j hn u
  have hm := (planeStorage_continuous ν g ε j).measurable.comp (microPath_measurable_at (n:=n) (M:=M) hν hg hε d u)
  have hi : Integrable (fun z : PreparedSample n M => sigma z.1.2*planeStorage ν g ε j (microPath ν g ε d z u)) P := by
    apply hB.integrable_sq.mono' ((sigma_phase_continuous.measurable.comp measurable_fst).mul hm).aestronglyMeasurable
    apply ae_of_all; intro z
    have h1 := (h z).1
    rw [Real.norm_eq_abs,abs_mul,sq]
    exact mul_le_mul h1 ((h z).2 d hd u ⟨u.coe_nonneg,le_rfl⟩) (abs_nonneg _) (h0 z)
  unfold biasedStorageCorrelation
  letI := gibbs_probability (n:=n) (M:=M) hν hg hε
  rw [show P=(G).prod (bathLaw M) from rfl,integral_prod _ hi]
  apply integral_congr_ae; apply ae_of_all; intro x
  change (∫ w,sigma x.2*planeStorage ν g ε j (microPath ν g ε d (x,w) u) ∂bathLaw M)=_
  rw [integral_const_mul]; rfl

/-- At every later nonnegative time the actual storage mean has right time
derivative equal to bias times the two-time correlation in the biased flow. -/
theorem biased_storage_right_derivative (hn : 0<n) {d : ℝ} (hd : |d|≤1) {u : ℝ} (hu : 0≤u) :
    HasDerivWithinAt (biasedStorageMean n M ν g ε j d) (d*biasedStorageCorrelation n M ν g ε j d u) (Ioi u) u := by
  let v : ℝ≥0 := ⟨u,hu⟩
  have hd2 : |d|≤2 := hd.trans (by norm_num)
  have h := storage_prepared_score (M:=M) hν hg hε j hn v hd2
  dsimp only at h
  rw [← biasedStorageCorrelation_pairing (M:=M) hν hg hε j hn v hd2] at h
  have hs : Tendsto (fun r : ℝ => r-u) (𝓝[>] u) (𝓝[>] (0:ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr; refine ⟨?_,?_⟩
    · simpa using ((continuous_id.sub (continuous_const (y:=u))).continuousAt (x:=u)).tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi u))
    · filter_upwards [self_mem_nhdsWithin] with r hr using (show r-u ∈ Ioi (0:ℝ) from sub_pos.mpr (show u<r from hr))
  apply (hasDerivWithinAt_iff_tendsto_slope' (show u ∉ Ioi u from lt_irrefl u)).mpr
  apply (h.comp hs).congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr' : u<r := hr
  let t : ℝ≥0 := ⟨r-u,(sub_pos.mpr hr').le⟩
  let f := propagatedStorage (n:=n) (M:=M) ν g ε j d u
  have hm := microPath_measurable_at (n:=n) (M:=M) hν hg hε d (r-u)
  have hf := propagatedStorage_measurable (n:=n) (M:=M) hν hg hε j d u
  have e := physical_mean_window_difference (M:=M) hν hg hε t v d (planeStorage ν g ε j) (planeStorage_continuous ν g ε j).measurable
    (biased_endpoint_storage_integrable hν hg hε j hn hd _) (biased_endpoint_storage_integrable hν hg hε j hn hd _)
  have h1 : ((t+v:ℝ≥0):ℝ)=r := by change r-u+u=r; ring
  have h2 : (r-u).toNNReal=t := Real.toNNReal_of_nonneg _
  have h3 : u.toNNReal=v := Real.toNNReal_of_nonneg _
  have h4 : r.toNNReal=t+v := by rw [←h1,Real.toNNReal_coe]
  have ee : biasedStorageMean n M ν g ε j d r-biasedStorageMean n M ν g ε j d u =
      (∫ x,f x ∂(P).map (preparedState ν g ε d t))-∫ x,f x ∂G := by
    simpa only [biasedStorageMean,f,propagatedStorage,microPath,h3,h4] using e
  change ((∫ z,f (microPath ν g ε d z (r-u)) ∂P)-∫ x,f x ∂G)/(r-u)=slope _ _ _
  have hm' : Measurable (preparedState (n:=n) (M:=M) ν g ε d t) := by simpa only [microPath,h2] using hm
  rw [integral_map hm'.aemeasurable hf.aestronglyMeasurable] at ee
  rw [slope_def_field,ee]; simp only [f,microPath,h2]

end
end SlabHeat3D
