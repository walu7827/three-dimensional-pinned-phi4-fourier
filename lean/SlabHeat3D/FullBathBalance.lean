import SlabHeat3D.PhysicalHeat
/-! Equal-temperature simultaneous midpoint updates at both original faces.
The fresh random vector has exactly the joint law of the increments on the
prepared filtration. Only face momenta change during this reservoir step. -/
namespace SlabHeat3D
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal BigOperators
noncomputable section
variable {n M : ℕ} [NeZero M]

private theorem involution_volume {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
    (F : E →ₗ[ℝ] E) (hF₂ : Function.Involutive F) : MeasurePreserving F volume volume := by
  have hm : Measurable F := F.continuous_of_finiteDimensional.measurable
  have hF : F.comp F = LinearMap.id := LinearMap.ext hF₂
  have hd := congrArg LinearMap.det hF
  rw [LinearMap.det_comp,LinearMap.det_id] at hd
  have h1 : |LinearMap.det F| = 1 := by
    have h' : LinearMap.det F = 1 ∨ LinearMap.det F = -1 := by
      rcases mul_self_eq_one_iff.mp hd with H|H <;> tauto
    rcases h' with H|H <;> simp [H]
  refine ⟨hm,?_⟩
  change Measure.map F volume = volume
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar _ (show LinearMap.det F ≠ 0 by intro he; simp [he] at hd),
    abs_inv,h1]
  simp

private theorem invariant_density {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {F : E → E} (hF : MeasurePreserving F μ μ) (w : E → ℝ≥0∞) (hw : Measurable w)
    (h : ∀ x, w (F x) = w x) : MeasurePreserving F (μ.withDensity w) (μ.withDensity w) := by
  refine ⟨hF.measurable,?_⟩
  ext A hA
  rw [Measure.map_apply hF.measurable hA,withDensity_apply _ (hF.measurable hA),withDensity_apply _ hA,
    ← lintegral_indicator (hF.measurable hA),← lintegral_indicator hA]
  have he : (F ⁻¹' A).indicator w = fun x => A.indicator w (F x) := by
    funext x; by_cases hx : F x ∈ A
    · simp [Set.indicator,hx,h]
    · simp [Set.indicator,hx]
  rw [he]
  exact hF.lintegral_comp (hw.indicator hA)

def midC (h : ℝ≥0) : ℝ := (1-(h:ℝ)/2)/(1+(h:ℝ)/2)
def midS (h : ℝ≥0) : ℝ := Real.sqrt (2*(h:ℝ))/(1+(h:ℝ)/2)

private theorem mid_unit (h : ℝ≥0) : midC h ^ 2 + midS h ^ 2 = 1 := by
  have hn : 1+(h:ℝ)/2 ≠ 0 := by positivity
  simp only [midC,midS,div_pow,Real.sq_sqrt (by positivity : 0 ≤ 2*(h:ℝ))]
  field_simp; ring

/-- Standard normal read from the actual port on this time cell. -/
def standardizedBath (i : BathPort M) (t h : ℝ≥0) (z : PreparedSample n M) :=
  bathIncrement i t h z / Real.sqrt (h:ℝ)

private def faceAt (j : Site n M) : Option (BathPort M) :=
  if j.1 = 0 then some (false,j.2) else if j.1=Fin.last n then some (true,j.2) else none

omit [NeZero M] in
private theorem faceAt_site (hn : 0<n) (i : BathPort M) : faceAt (heatSite (n:=n) i) = some i := by
  have h : Fin.last n ≠ (0 : Fin (n+1)) := by intro he; have := congrArg Fin.val he; change n=0 at this; omega
  rcases i with ⟨b,a⟩; cases b <;> simp [heatSite,faceAt,left,right,h]

omit [NeZero M] in
private theorem site_faceAt {j : Site n M} {i : BathPort M} (hj : faceAt j = some i) : heatSite i = j := by
  rcases j with ⟨k,a⟩; unfold faceAt at hj; split at hj
  · cases hj; simp_all [heatSite,left]
  · split at hj
    · cases hj; simp_all [heatSite,right]
    · contradiction

def reservoirNormals (M : ℕ) [NeZero M] : Measure (BathPort M → ℝ) := Measure.pi fun _ => gaussianReal 0 1
private def noisePDF (u : BathPort M → ℝ) := ∏ i, gaussianPDFReal 0 1 (u i)

private theorem normals_density : reservoirNormals M =
    volume.withDensity (fun u => ENNReal.ofReal (noisePDF (M:=M) u)) := by
  classical
  unfold reservoirNormals
  apply Measure.pi_eq
  intro A hA
  have hnn (u : BathPort M → ℝ) : 0 ≤ noisePDF u := Finset.prod_nonneg (fun i _ => gaussianPDFReal_nonneg ..)
  have hi : Integrable (noisePDF (M:=M)) := Integrable.fintype_prod (μ:=fun _ => volume) (fun _ => integrable_gaussianPDFReal 0 1)
  rw [withDensity_apply _ (MeasurableSet.univ_pi hA),← ofReal_integral_eq_lintegral_ofReal hi.restrict (ae_of_all _ hnn)]
  change ENNReal.ofReal (∫ u, noisePDF u ∂(Measure.pi (fun _ : BathPort M => (volume : Measure ℝ))).restrict (univ.pi A)) = _
  rw [Measure.restrict_pi_pi,show (∫ u, noisePDF u ∂Measure.pi (fun i => (volume : Measure ℝ).restrict (A i))) =
    ∏ i, ∫ x in A i, gaussianPDFReal 0 1 x from integral_fintype_prod_eq_prod _]
  rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg (gaussianPDFReal_nonneg _ _))]
  exact Finset.prod_congr rfl (fun i _ => (gaussianReal_apply_eq_integral 0 one_ne_zero (A i)).symm)

private def mixFaces (c s : ℝ) (z : Phase n M × (BathPort M → ℝ)) : Phase n M × (BathPort M → ℝ) :=
  ((z.1.1, fun j => match faceAt j with
    | none => z.1.2 j
    | some i => c*z.1.2 j+s*z.2 i),
    fun i => s*z.1.2 (heatSite i)-c*z.2 i)

private def mixFacesLinear (c s : ℝ) :
    (Phase n M × (BathPort M → ℝ)) →ₗ[ℝ] (Phase n M × (BathPort M → ℝ)) where
  toFun := mixFaces c s
  map_add' z w := by
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · rfl
    · funext j; cases hj : faceAt j <;> simp [mixFaces,hj]; ring
    · funext i; simp [mixFaces]; ring
  map_smul' r z := by
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · rfl
    · funext j; cases hj : faceAt j <;> simp [mixFaces,hj]; ring
    · funext i; simp [mixFaces]; ring

omit [NeZero M] in
private theorem faces_involution (hn : 0<n) {c s : ℝ} (hu : c^2+s^2=1) :
    Function.Involutive (mixFaces (n:=n) (M:=M) c s) := by
  intro z; refine Prod.ext (Prod.ext ?_ ?_) ?_
  · rfl
  · funext j; cases hj : faceAt j with
    | none => simp only [mixFaces,hj]
    | some i => simp only [mixFaces,hj,site_faceAt hj]; linear_combination z.1.2 j * hu
  · funext i; simp only [mixFaces,faceAt_site hn]; linear_combination z.2 i * hu

private theorem faces_energy (hn : 0<n) (ν g ε : ℝ) {c s : ℝ} (hu : c^2+s^2=1)
    (z : Phase n M × (BathPort M → ℝ)) :
    energy ν g ε (mixFaces c s z).1 + (∑ i, (mixFaces c s z).2 i^2/2) =
    energy ν g ε z.1 + ∑ i, z.2 i^2/2 := by
  classical
  let w := mixFaces c s z
  let D := fun j => w.1.2 j^2/2-z.1.2 j^2/2
  have hInj : Function.Injective (heatSite (n:=n) (M:=M)) := fun i j hij =>
    Option.some.inj ((faceAt_site hn i).symm.trans ((congrArg faceAt hij).trans (faceAt_site hn j)))
  have hzero (j : Site n M) (hj : j ∉ Finset.univ.image heatSite) : D j = 0 := by
    cases h : faceAt j with
    | none => simp [D,w,mixFaces,h]
    | some i => exact (hj (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,site_faceAt h⟩)).elim
  have hd : (∑ i, D (heatSite i)) = ∑ j, D j :=
    (Finset.sum_image (f:=D) (fun _ _ _ _ he => hInj he)).symm.trans
      (Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => hzero j hj))
  have hd' (i) : D (heatSite i) = z.2 i^2/2-w.2 i^2/2 := by
    simp only [D,w,mixFaces,faceAt_site hn]
    linear_combination (z.1.2 (heatSite i)^2+z.2 i^2)/2 * hu
  simp_rw [hd'] at hd
  simp only [D,Finset.sum_sub_distrib] at hd
  change (∑ j, w.1.2 j^2/2) + potential ν g ε z.1.1 + _ = (∑ j, z.1.2 j^2/2) + potential ν g ε z.1.1 + _
  change _ + (∑ i, w.2 i^2/2) = _
  linarith only [hd]

private theorem noisePDF_eq (u : BathPort M → ℝ) :
    noisePDF u = ((Real.sqrt (2*Real.pi))⁻¹)^(Fintype.card (BathPort M)) * Real.exp (-(∑ i, u i^2/2)) := by
  simp only [noisePDF,gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero,Finset.prod_mul_distrib,
    Finset.prod_const,Finset.card_univ,← Real.exp_sum,← Finset.sum_neg_distrib,neg_div]

private theorem faces_measure (hn : 0<n) (ν g ε : ℝ) {c s : ℝ} (hu : c^2+s^2=1) :
    let μ := (gibbs n M ν g ε).prod (reservoirNormals M)
    MeasurePreserving (mixFaces c s) μ μ := by
  haveI : (volume : Measure (Field n M)).IsAddHaarMeasure := isAddHaarMeasure_volume_pi _
  haveI : (volume : Measure (Phase n M)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  haveI : (volume : Measure (BathPort M → ℝ)).IsAddHaarMeasure := isAddHaarMeasure_volume_pi _
  haveI : (volume : Measure (Phase n M × (BathPort M → ℝ))).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have hm := involution_volume (mixFacesLinear (n:=n) (M:=M) c s) (faces_involution hn hu)
  have hw : Measurable (fun x : Phase n M => ENNReal.ofReal (weight ν g ε x.1 x.2 / partition n M ν g ε)) :=
    ((weight_continuous ν g ε).measurable.div_const _).ennreal_ofReal
  have hp : Measurable (fun u : BathPort M → ℝ => ENNReal.ofReal (noisePDF u)) := by unfold noisePDF; fun_prop
  dsimp only; rw [gibbs,normals_density,prod_withDensity hw hp]
  apply invariant_density hm _ ((hw.comp measurable_fst).mul (hp.comp measurable_snd))
  intro z
  let w := mixFaces c s z
  let Z := partition n M ν g ε
  change ENNReal.ofReal (weight ν g ε w.1.1 w.1.2/Z) * ENNReal.ofReal (noisePDF w.2) =
    ENNReal.ofReal (weight ν g ε z.1.1 z.1.2/Z) * ENNReal.ofReal (noisePDF z.2)
  simp_rw [noisePDF_eq]
  rw [← ENNReal.ofReal_mul' (by positivity),← ENNReal.ofReal_mul' (by positivity)]
  apply congrArg ENNReal.ofReal
  have HE : Real.exp (-energy ν g ε w.1) * Real.exp (-(∑ i, w.2 i^2/2)) =
    Real.exp (-energy ν g ε z.1) * Real.exp (-(∑ i, z.2 i^2/2)) := by
    rw [← Real.exp_add,← Real.exp_add]; congr 1
    linarith only [faces_energy hn ν g ε hu z]
  change Real.exp (-energy ν g ε w.1)/Z * _ = Real.exp (-energy ν g ε z.1)/Z * _
  linear_combination (Z⁻¹*((Real.sqrt (2*Real.pi))⁻¹)^(Fintype.card (BathPort M))) * HE

def reservoirMidpoint (h : ℝ≥0) (x : Phase n M) (u : BathPort M → ℝ) : Phase n M :=
  (mixFaces (midC h) (midS h) (x,u)).1

theorem reservoirMidpoint_measurable (h : ℝ≥0) : Measurable
    (fun z : Phase n M × (BathPort M → ℝ) => reservoirMidpoint h z.1 z.2) :=
  measurable_fst.comp (mixFacesLinear (n:=n) (M:=M) (midC h) (midS h)).continuous_of_finiteDimensional.measurable

omit [NeZero M] in
theorem reservoirMidpoint_interior (h : ℝ≥0) (x : Phase n M) (u : BathPort M → ℝ)
    (j : Site n M) (hl : j.1 ≠ 0) (hr : j.1 ≠ Fin.last n) :
    (reservoirMidpoint h x u).2 j = x.2 j := by simp [reservoirMidpoint,mixFaces,faceAt,hl,hr]

omit [NeZero M] in
theorem reservoirMidpoint_original_increment (hn : 0<n) (x : Phase n M) (z : PreparedSample n M)
    (i : BathPort M) (t : ℝ≥0) {h : ℝ≥0} (hh : 0<h) :
    let y := reservoirMidpoint h x (fun j => standardizedBath j t h z)
    portP i y - portP i x = -(h:ℝ)*(portP i x + portP i y)/2 + Real.sqrt 2 * bathIncrement i t h z := by
  dsimp only
  simp only [portP,reservoirMidpoint,mixFaces,faceAt_site hn,midC,midS,standardizedBath]
  rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  have hz : Real.sqrt (h:ℝ) ≠ 0 := (Real.sqrt_pos.mpr (show 0 < (h:ℝ) from hh)).ne'
  have hd : 1+(h:ℝ)/2 ≠ 0 := by positivity
  field_simp; ring

def momentumReverse (x : Phase n M) : Phase n M := (x.1,-x.2)

theorem momentumReverse_gibbs (ν g ε : ℝ) :
    MeasurePreserving momentumReverse (gibbs n M ν g ε) (gibbs n M ν g ε) := by
  letI : (volume : Measure (Field n M)).IsAddHaarMeasure := isAddHaarMeasure_volume_pi _
  have hv : MeasurePreserving (momentumReverse (n:=n) (M:=M)) volume volume :=
    (MeasurePreserving.id (volume : Measure (Field n M))).prod (Measure.measurePreserving_neg (volume : Measure (Field n M)))
  apply invariant_density hv _ (((weight_continuous ν g ε).measurable.div_const _).ennreal_ofReal)
  intro x; simp [momentumReverse,weight,hamiltonian]

private theorem reverse_with_normals (ν g ε : ℝ) :
    MeasurePreserving (fun z : Phase n M × (BathPort M → ℝ) => (momentumReverse z.1,-z.2))
      ((gibbs n M ν g ε).prod (reservoirNormals M)) ((gibbs n M ν g ε).prod (reservoirNormals M)) := by
  letI : SFinite (gibbs n M ν g ε) := by unfold gibbs; infer_instance
  letI : IsProbabilityMeasure (reservoirNormals M) := by unfold reservoirNormals; infer_instance
  have hg : MeasurePreserving (fun x : ℝ => -x) (gaussianReal 0 1) (gaussianReal 0 1) :=
    ⟨measurable_neg,by simpa only [neg_zero] using gaussianReal_map_neg (μ:=0) (v:=1)⟩
  exact (momentumReverse_gibbs ν g ε).prod
    (measurePreserving_pi (fun _ : BathPort M => gaussianReal 0 1) _ (fun _ => hg))

omit [NeZero M] in
private theorem reverse_midpoint (h : ℝ≥0) (x : Phase n M) (u : BathPort M → ℝ) :
    reservoirMidpoint h (momentumReverse x) (-u) = momentumReverse (reservoirMidpoint h x u) := by
  refine Prod.ext rfl ?_
  funext j; cases hj : faceAt j <;> simp [reservoirMidpoint,momentumReverse,mixFaces,hj,add_comm]

theorem reservoirMidpoint_reversal (hn : 0<n) (ν g ε : ℝ) (h : ℝ≥0) :
    let μ := (gibbs n M ν g ε).prod (reservoirNormals M)
    let Y := fun z : Phase n M × (BathPort M → ℝ) => reservoirMidpoint h z.1 z.2
    Measure.map (fun z => (z.1,Y z)) μ =
      Measure.map (fun z => (momentumReverse (Y z),momentumReverse z.1)) μ := by
  let μ := (gibbs n M ν g ε).prod (reservoirNormals M)
  let F := mixFaces (n:=n) (M:=M) (midC h) (midS h)
  let J := fun z : Phase n M × (BathPort M → ℝ) => (momentumReverse z.1,-z.2)
  let G := fun z : Phase n M × (BathPort M → ℝ) => (z.1,(F z).1)
  have hm : MeasurePreserving F μ μ := faces_measure hn ν g ε (mid_unit h)
  have hj : MeasurePreserving J μ μ := reverse_with_normals ν g ε
  have hg : Measurable G := measurable_fst.prodMk (measurable_fst.comp hm.measurable)
  have hmap := (hj.comp hm).map_eq
  change Measure.map G μ = _
  conv_lhs => rw [← hmap]
  rw [Measure.map_map hg (hj.comp hm).measurable]
  congr 1; funext z
  change (momentumReverse (F z).1,reservoirMidpoint h (momentumReverse (F z).1) (-(F z).2)) = _
  rw [reverse_midpoint,show reservoirMidpoint h (F z).1 (F z).2 = z.1 from congrArg Prod.fst (faces_involution hn (mid_unit h) z)]
  rfl

theorem reservoirMidpoint_stationary (hn : 0<n) (ν g ε : ℝ) (h : ℝ≥0) :
    Measure.map (fun z : Phase n M × (BathPort M → ℝ) => reservoirMidpoint h z.1 z.2)
      ((gibbs n M ν g ε).prod (reservoirNormals M)) = gibbs n M ν g ε := by
  have hm := faces_measure (M:=M) hn ν g ε (mid_unit h)
  have he := congrArg (Measure.map Prod.fst) hm.map_eq
  letI : IsProbabilityMeasure (reservoirNormals M) := by unfold reservoirNormals; infer_instance
  rw [Measure.map_map measurable_fst hm.measurable,Measure.map_fst_prod] at he
  simpa only [measure_univ,one_smul] using he

theorem standardizedBath_vector_law {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε)
    (t : ℝ≥0) {h : ℝ≥0} (hh : 0<h) :
    HasLaw (fun z : PreparedSample n M => fun i => standardizedBath i t h z) (reservoirNormals M) (preparedLaw n M ν g ε) := by
  let f := fun w : ℝ≥0 → ℝ => w h / Real.sqrt (h:ℝ)
  have hl : HasLaw f (gaussianReal 0 1) gaussianLimit := by
    have H := gaussianReal_div_const (hasLaw_eval_gaussianLimit (t:=h)) (Real.sqrt (h:ℝ))
    have hv : (⟨Real.sqrt (h:ℝ)^2,sq_nonneg _⟩ : ℝ≥0) = h := NNReal.eq (Real.sq_sqrt h.coe_nonneg)
    simpa only [zero_div,hv,div_self hh.ne'] using H
  have hm : MeasurePreserving f gaussianLimit (gaussianReal 0 1) := ⟨(measurable_pi_apply h).div_const _,hl.map_eq⟩
  exact (measurePreserving_pi (fun _ : BathPort M => gaussianLimit) (fun _ => gaussianReal 0 1) (fun _ => hm)).hasLaw.comp
    (futureBath_hasLaw hν hg hε t)

theorem prepared_reservoir_cell_law {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε)
    (t : ℝ≥0) {h : ℝ≥0} (hh : 0<h) {X : PreparedSample n M → Phase n M}
    (hX : Measurable[bathFiltration n M t] X) (hx : HasLaw X (gibbs n M ν g ε) (preparedLaw n M ν g ε)) :
    HasLaw (fun z => (X z,fun i => standardizedBath i t h z))
      ((gibbs n M ν g ε).prod (reservoirNormals M)) (preparedLaw n M ν g ε) := by
  let P := preparedLaw n M ν g ε
  let U := fun z : PreparedSample n M => fun i => standardizedBath i t h z
  letI := prepared_probability (n:=n) (M:=M) hν hg hε
  have hu := standardizedBath_vector_law (n:=n) (M:=M) hν hg hε t hh
  have hi : IndepFun X U P := future_indep_past hν hg hε t
    (F:=fun w : BathSample M => fun i => w i h / Real.sqrt (h:ℝ))
    (measurable_pi_lambda _ (fun i => (((measurable_pi_apply h).comp (measurable_pi_apply i)).div_const _))) hX
  exact ⟨hx.aemeasurable.prodMk hu.aemeasurable,((indepFun_iff_map_prod_eq_prod_map_map hx.aemeasurable hu.aemeasurable).mp hi).trans
    (by rw [hx.map_eq,hu.map_eq])⟩

theorem initial_reservoir_reversal (hn : 0<n) {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε)
    {h : ℝ≥0} (hh : 0<h) :
    let X := preparedState (n:=n) (M:=M) ν g ε 0 0
    let Y := fun z => reservoirMidpoint h (X z) (fun i => standardizedBath i 0 h z)
    Measure.map (fun z => (X z,Y z)) (preparedLaw n M ν g ε) =
      Measure.map (fun z => (momentumReverse (Y z),momentumReverse (X z))) (preparedLaw n M ν g ε) := by
  let X := preparedState (n:=n) (M:=M) ν g ε 0 0
  have hX : Measurable[bathFiltration n M 0] X := (preparedState_progMeasurable hν hg hε 0).stronglyAdapted.adapted 0
  have hx := prepared_reservoir_cell_law hν hg hε 0 hh hX (preparedState_initial_law hν hg hε 0)
  have hm : Measurable (fun z => (X z,fun i => standardizedBath i 0 h z)) :=
    (hX.mono ((bathFiltration n M).le 0) le_rfl).prodMk (measurable_pi_lambda _ (fun i => (bathIncrement_measurable i 0 h).div_const _))
  let F := fun z : Phase n M × (BathPort M → ℝ) => reservoirMidpoint h z.1 z.2
  have hF : Measurable F := measurable_fst.comp (faces_measure hn ν g ε (mid_unit h)).measurable
  have hJ := (momentumReverse_gibbs (n:=n) (M:=M) ν g ε).measurable
  have H := reservoirMidpoint_reversal (M:=M) hn ν g ε h
  dsimp only at H
  rw [← hx.map_eq,Measure.map_map (measurable_fst.prodMk hF) hm,
    Measure.map_map (show Measurable (fun z : Phase n M × (BathPort M → ℝ) => (momentumReverse (reservoirMidpoint h z.1 z.2),momentumReverse z.1)) from (hJ.comp hF).prodMk (hJ.comp measurable_fst)) hm] at H
  exact H

end
end SlabHeat3D
