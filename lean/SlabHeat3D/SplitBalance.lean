import SlabHeat3D.HamiltonStep

/-! Forward and momentum-reversed equilibrium laws of the complete split
cell, and the signed Gibbs density defect accumulated on a bounded record. -/
namespace SlabHeat3D
open MeasureTheory Filter Set
open scoped ContDiff BigOperators NNReal ENNReal Topology
noncomputable section
variable {n M : ℕ} [NeZero M]

private theorem density_map {A B : Type*} [MeasurableSpace A] [MeasurableSpace B] {μ : Measure A}
    {ν : Measure B} {f : A → B} (hf : MeasurePreserving f μ ν) (g : B → ℝ≥0∞) (hg : Measurable g) :
    MeasurePreserving f (μ.withDensity (fun x => g (f x))) (ν.withDensity g) := by
  refine ⟨hf.measurable,?_⟩; ext S hS
  rw [Measure.map_apply hf.measurable hS,withDensity_apply _ (hf.measurable hS),withDensity_apply _ hS,
    ← lintegral_indicator (hf.measurable hS),← lintegral_indicator hS]
  have he : (f ⁻¹' S).indicator (fun x => g (f x)) = fun x => S.indicator g (f x) := by
    funext x; by_cases hx : f x ∈ S <;> simp [Set.indicator,hx]
  rw [he]; exact hf.lintegral_comp (hg.indicator hS)

def verletBack (ν g ε a : ℝ) (x : Phase n M) := momentumReverse (verletStep ν g ε a (momentumReverse x))

theorem verletBack_apply_step (ν g ε a : ℝ) (x : Phase n M) :
    verletBack ν g ε a (verletStep ν g ε a x) = x := by
  unfold verletBack
  rw [verletStep_reversed]
  simp [momentumReverse]

theorem verletStep_apply_back (ν g ε a : ℝ) (x : Phase n M) :
    verletStep ν g ε a (verletBack ν g ε a x) = x := by
  unfold verletBack
  rw [verletStep_reversed]
  simp [momentumReverse]

def verletGibbsWeight (ν g ε a : ℝ) (x : Phase n M) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (energy ν g ε x - energy ν g ε (verletBack ν g ε a x)))

omit [NeZero M] in
private theorem reverse_cont : Continuous (momentumReverse (n:=n) (M:=M)) := continuous_fst.prodMk continuous_snd.neg

private theorem back_cont (ν g ε a : ℝ) : Continuous (verletBack (n:=n) (M:=M) ν g ε a) :=
  reverse_cont.comp ((verletStep_continuous ν g ε a).comp reverse_cont)

private theorem kw_meas (ν g ε a : ℝ) : Measurable (verletGibbsWeight (n:=n) (M:=M) ν g ε a) := by
  have H := (smooth_energy (n:=n) (M:=M) ν g ε).continuous
  exact (H.sub (H.comp (back_cont ν g ε a))).rexp.measurable.ennreal_ofReal

theorem verletStep_gibbs_map (ν g ε a : ℝ) :
    MeasurePreserving (verletStep (n:=n) (M:=M) ν g ε a) (gibbs n M ν g ε)
      ((gibbs n M ν g ε).withDensity (verletGibbsWeight ν g ε a)) := by
  let ρ := fun x : Phase n M => ENNReal.ofReal (weight ν g ε x.1 x.2 / partition n M ν g ε)
  let V := verletStep (n:=n) (M:=M) ν g ε a
  let v := verletBack (n:=n) (M:=M) ν g ε a
  let W := verletGibbsWeight (n:=n) (M:=M) ν g ε a
  have hρ : Measurable ρ := ((weight_continuous ν g ε).measurable.div_const _).ennreal_ofReal
  have he : (fun x => ρ (v x)) = ρ*W := by
    funext x; simp only [Pi.mul_apply,ρ,W,verletGibbsWeight]
    rw [← ENNReal.ofReal_mul' (Real.exp_nonneg _)]
    apply congrArg ENNReal.ofReal
    change Real.exp (-energy ν g ε (v x)) / _ = Real.exp (-energy ν g ε x) / _ * Real.exp (energy ν g ε x-energy ν g ε (v x))
    rw [div_mul_eq_mul_div,← Real.exp_add]; congr 2; ring
  have H := density_map (verletStep_volume (n:=n) (M:=M) ν g ε a) (fun x => ρ (v x)) (hρ.comp (back_cont ν g ε a).measurable)
  change MeasurePreserving V (volume.withDensity (fun x => ρ (v (V x)))) (volume.withDensity (fun x => ρ (v x))) at H
  have hi (x) : v (V x) = x := verletBack_apply_step ..
  simp_rw [hi] at H
  rw [he,withDensity_mul _ hρ (kw_meas ν g ε a)] at H
  exact H

def cellBathLaw (n M : ℕ) [NeZero M] (ν g ε : ℝ) (h : ℝ≥0) : Measure (Phase n M × Phase n M) :=
  Measure.map (fun z : Phase n M × (BathPort M → ℝ) => (z.1,reservoirMidpoint h z.1 z.2))
    ((gibbs n M ν g ε).prod (reservoirNormals M))

def splitEndpoints (ν g ε a : ℝ) (z : Phase n M × Phase n M) :=
  (verletBack ν g ε a z.1,verletStep ν g ε a z.2)

def splitCell (ν g ε : ℝ) (h : ℝ≥0) (z : Phase n M × (BathPort M → ℝ)) : Phase n M × Phase n M :=
  let V := verletStep (n:=n) (M:=M) ν g ε ((h:ℝ)/2)
  (z.1,V (reservoirMidpoint h (V z.1) z.2))

def reversePair (z : Phase n M × Phase n M) := (momentumReverse z.2,momentumReverse z.1)

/-- At nonzero mesh the forward and physically reversed *complete* cell have
the same equilibrium bath pair as reference. The displayed weights account
for both Hamiltonian half steps without a finite-mesh invariance assumption. -/
theorem splitCell_forward_reverse (hn : 0<n) {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε)
    (h : ℝ≥0) :
    let μ := (gibbs n M ν g ε).prod (reservoirNormals M)
    let B := cellBathLaw n M ν g ε h
    let V := splitEndpoints (n:=n) (M:=M) ν g ε ((h:ℝ)/2)
    let w := verletGibbsWeight (n:=n) (M:=M) ν g ε ((h:ℝ)/2)
    let S := splitCell (n:=n) (M:=M) ν g ε h
    Measure.map S μ = Measure.map V (B.withDensity (fun z => w z.1)) ∧
    Measure.map (reversePair ∘ S) μ = Measure.map V (B.withDensity (fun z => w (momentumReverse z.2))) := by
  let a := (h:ℝ)/2
  let V := verletStep (n:=n) (M:=M) ν g ε a
  let v := verletBack (n:=n) (M:=M) ν g ε a
  let w := verletGibbsWeight (n:=n) (M:=M) ν g ε a
  let μ := (gibbs n M ν g ε).prod (reservoirNormals M)
  let B := cellBathLaw n M ν g ε h
  let G := fun z : Phase n M × (BathPort M → ℝ) => (z.1,reservoirMidpoint h z.1 z.2)
  let L := splitEndpoints (n:=n) (M:=M) ν g ε a
  let R := reversePair (n:=n) (M:=M)
  let S := splitCell (n:=n) (M:=M) ν g ε h
  let D := fun z : Phase n M × (BathPort M → ℝ) => (V z.1,z.2)
  have hV := verletStep_gibbs_map (n:=n) (M:=M) ν g ε a
  letI := gibbs_probability (n:=n) (M:=M) hν hg hε
  letI : IsProbabilityMeasure (reservoirNormals M) := by unfold reservoirNormals; infer_instance
  letI : SFinite ((gibbs n M ν g ε).withDensity w) := inferInstance
  have hD : MeasurePreserving D μ (μ.withDensity (fun z => w z.1)) := by
    have H := hV.prod (MeasurePreserving.id (reservoirNormals M))
    rw [prod_withDensity_left (kw_meas ν g ε a)] at H
    exact H
  have hG : MeasurePreserving G μ B := by
    refine ⟨measurable_fst.prodMk ?_,rfl⟩
    -- The simultaneous step is an explicit finite-coordinate continuous update.
    exact (reservoirMidpoint_measurable (n:=n) (M:=M) h)
  have hR : Measurable R := (reverse_cont.comp continuous_snd).measurable.prodMk
    (reverse_cont.comp continuous_fst).measurable
  have hL : Measurable L := ((back_cont ν g ε a).comp continuous_fst).measurable.prodMk
    (((verletStep_continuous ν g ε a).comp continuous_snd).measurable)
  have hB : MeasurePreserving R B B := by
    refine ⟨hR,?_⟩
    change Measure.map R (Measure.map G μ) = Measure.map G μ
    rw [Measure.map_map hR hG.measurable]
    exact (reservoirMidpoint_reversal hn ν g ε h).symm
  have hW := density_map hG (fun z => w z.1) ((kw_meas ν g ε a).comp measurable_fst)
  have hD' : MeasurePreserving (G ∘ D) μ (B.withDensity (fun z => w z.1)) := hW.comp hD
  have hS (z) : (L ∘ G ∘ D) z = S z := by
    change (v (V z.1),_) = _; rw [show v (V z.1)=z.1 from verletBack_apply_step ..]; rfl
  have hS' : Measure.map S μ = Measure.map L (B.withDensity (fun z => w z.1)) := by
    rw [← hD'.map_eq,Measure.map_map hL hD'.measurable,show L ∘ G ∘ D = S from funext hS]
  refine ⟨hS',?_⟩
  have hLR (z) : R (L z) = L (R z) := by
    dsimp [R,L,reversePair,splitEndpoints,v,verletBack,momentumReverse]; simp only [neg_neg,Prod.mk.eta]
  have hB' := density_map hB (fun z => w (momentumReverse z.2)) ((kw_meas ν g ε a).comp (reverse_cont.comp continuous_snd).measurable)
  have hfin : MeasurePreserving R (B.withDensity (fun z => w z.1)) (B.withDensity (fun z => w (momentumReverse z.2))) := by
    convert hB' using 1
    congr 1; funext z; simp [R,reversePair,momentumReverse]
  change Measure.map (R ∘ S) μ = _
  have hmS : Measurable S := (funext hS) ▸ hL.comp (hG.measurable.comp hD.measurable)
  rw [← Measure.map_map hR hmS,hS',Measure.map_map hR hL,show R ∘ L = L ∘ R from funext hLR,
    ← Measure.map_map hL hR,hfin.map_eq]


/-- Log ratio of the forward to the reversed Gibbs weights, expressed using
the two states bracketing the actual simultaneous bath update. -/
def cellEnergyDefect (ν g ε a : ℝ) (ab : Phase n M × Phase n M) :=
  energy ν g ε ab.1 - energy ν g ε (verletBack ν g ε a ab.1) +
  (energy ν g ε (verletStep ν g ε a ab.2)-energy ν g ε ab.2)

theorem cellWeight_ratio (ν g ε a : ℝ) (ab : Phase n M × Phase n M) :
    verletGibbsWeight ν g ε a ab.1 = ENNReal.ofReal (Real.exp (cellEnergyDefect ν g ε a ab)) *
      verletGibbsWeight ν g ε a (momentumReverse ab.2) := by
  have hj (x : Phase n M) : energy ν g ε (momentumReverse x) = energy ν g ε x := by
    simp [energy,momentumReverse,hamiltonian]
  have hv (x : Phase n M) : verletBack ν g ε a (momentumReverse x) = momentumReverse (verletStep ν g ε a x) := by
    simp [verletBack,momentumReverse]
  simp only [verletGibbsWeight,hv,hj]
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add]
  unfold cellEnergyDefect; congr 2; ring

theorem cellEnergyDefect_bound (ν g ε R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a ∈ Icc (0:ℝ) 1, ∀ ab : Phase n M × Phase n M,
      ‖verletBack ν g ε a ab.1‖ ≤ R → ‖ab.2‖ ≤ R → |cellEnergyDefect ν g ε a ab| ≤ 2*C*a^2 := by
  obtain ⟨C,hC,h⟩ := verletStep_energy_error (n:=n) (M:=M) ν g ε R
  refine ⟨C,hC,?_⟩
  intro a ha ab hA hB
  have h₁ := h _ hA a ha
  rw [verletStep_apply_back] at h₁
  exact (abs_add_le ..).trans ((add_le_add h₁ (h _ hB a ha)).trans_eq (by ring))

/-- On any bounded run of N complete split cells the product of the local
weight ratios has log-error at most O(T²/N), without a cancellation of signs. -/
theorem splitRecord_defect_sum (ν g ε R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {N : ℕ}, 0 < N → ∀ (T : ℝ≥0), (T:ℝ)/(2*N) ≤ 1 →
      ∀ ab : ℕ → Phase n M × Phase n M,
      (∀ k < N, ‖verletBack ν g ε ((T:ℝ)/(2*N)) (ab k).1‖ ≤ R ∧ ‖(ab k).2‖ ≤ R) →
      |∑ k ∈ Finset.range N, cellEnergyDefect ν g ε ((T:ℝ)/(2*N)) (ab k)| ≤ C*(T:ℝ)^2/(2*N) := by
  obtain ⟨C,hC,h⟩ := cellEnergyDefect_bound (n:=n) (M:=M) ν g ε R
  refine ⟨C,hC,?_⟩
  intro N hN T ha ab hb
  have hh : 0 ≤ (T:ℝ)/(2*N) := by positivity
  apply (Finset.abs_sum_le_sum_abs ..).trans
  apply (Finset.sum_le_sum (fun k hk => h _ ⟨hh,ha⟩ _ (hb k (Finset.mem_range.mp hk)).1 (hb k (Finset.mem_range.mp hk)).2)).trans
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  have hz : (N:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  apply le_of_eq; field_simp

/-- The measured cell log ratio, as a function of its physical endpoints. -/
def endpointEnergyDefect (ν g ε a : ℝ) (xy : Phase n M × Phase n M) :=
  energy ν g ε (verletStep ν g ε a xy.1)-energy ν g ε xy.1 +
    (energy ν g ε xy.2-energy ν g ε (verletBack ν g ε a xy.2))

theorem splitCell_balance_density (hn : 0<n) {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε)
    (h : ℝ≥0) :
    let μ := (gibbs n M ν g ε).prod (reservoirNormals M)
    let S := splitCell (n:=n) (M:=M) ν g ε h
    Measure.map S μ = (Measure.map (reversePair ∘ S) μ).withDensity
      (fun xy => ENNReal.ofReal (Real.exp (endpointEnergyDefect ν g ε ((h:ℝ)/2) xy))) := by
  let a := (h:ℝ)/2
  let B := cellBathLaw n M ν g ε h
  let L := splitEndpoints (n:=n) (M:=M) ν g ε a
  let w := verletGibbsWeight (n:=n) (M:=M) ν g ε a
  let F := fun xy : Phase n M × Phase n M => ENNReal.ofReal (Real.exp (endpointEnergyDefect ν g ε a xy))
  let r := fun ab : Phase n M × Phase n M => w (momentumReverse ab.2)
  have hL : Measurable L := ((back_cont ν g ε a).comp continuous_fst).measurable.prodMk
    (((verletStep_continuous ν g ε a).comp continuous_snd).measurable)
  have hr : Measurable r := (kw_meas ν g ε a).comp (reverse_cont.comp continuous_snd).measurable
  have hF : Measurable F := by
    have hE := (smooth_energy (n:=n) (M:=M) ν g ε).continuous
    exact (((hE.comp ((verletStep_continuous ν g ε a).comp continuous_fst)).sub (hE.comp continuous_fst)).add
      ((hE.comp continuous_snd).sub (hE.comp ((back_cont ν g ε a).comp continuous_snd)))).rexp.measurable.ennreal_ofReal
  have hv (ab : Phase n M × Phase n M) : endpointEnergyDefect ν g ε a (L ab) = cellEnergyDefect ν g ε a ab := by
    simp only [L,splitEndpoints,endpointEnergyDefect,cellEnergyDefect,verletStep_apply_back,verletBack_apply_step]
  have H := splitCell_forward_reverse (M:=M) hn hν hg hε h
  dsimp only at H ⊢
  rw [H.1,H.2]
  change Measure.map L (B.withDensity (fun ab => w ab.1)) = (Measure.map L (B.withDensity r)).withDensity F
  have hm : MeasurePreserving L (B.withDensity r) (Measure.map L (B.withDensity r)) := ⟨hL,rfl⟩
  rw [← (density_map hm F hF).map_eq,← withDensity_mul B hr (show Measurable (fun x => F (L x)) from hF.comp hL)]
  congr 2
  funext ab
  change verletGibbsWeight ν g ε a ab.1 = _ * ENNReal.ofReal (Real.exp (endpointEnergyDefect ν g ε a (L ab)))
  rw [hv,mul_comm]
  exact cellWeight_ratio ν g ε a ab

theorem prepared_splitCell_balance (hn : 0<n) {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε)
    {h : ℝ≥0} (hh : 0<h) :
    let X := preparedState (n:=n) (M:=M) ν g ε 0 0
    let Y := fun z => splitCell ν g ε h (X z,fun i => standardizedBath i 0 h z)
    let P := preparedLaw n M ν g ε
    Measure.map Y P = (Measure.map (reversePair ∘ Y) P).withDensity
      (fun xy => ENNReal.ofReal (Real.exp (endpointEnergyDefect ν g ε ((h:ℝ)/2) xy))) := by
  let X := preparedState (n:=n) (M:=M) ν g ε 0 0
  let U := fun z : PreparedSample n M => (X z,fun i => standardizedBath i 0 h z)
  let S := splitCell (n:=n) (M:=M) ν g ε h
  let P := preparedLaw n M ν g ε
  have hX : Measurable[bathFiltration n M 0] X := (preparedState_progMeasurable hν hg hε 0).stronglyAdapted.adapted 0
  have hx := prepared_reservoir_cell_law hν hg hε 0 hh hX (preparedState_initial_law hν hg hε 0)
  have hm : Measurable U := (hX.mono ((bathFiltration n M).le 0) le_rfl).prodMk
    (measurable_pi_lambda _ (fun i => (bathIncrement_measurable i 0 h).div_const _))
  have hV := (verletStep_continuous (n:=n) (M:=M) ν g ε ((h:ℝ)/2)).measurable
  have hS : Measurable S := measurable_fst.prodMk
    (hV.comp ((reservoirMidpoint_measurable h).comp ((hV.comp measurable_fst).prodMk measurable_snd)))
  have hR : Measurable (reversePair (n:=n) (M:=M)) := (reverse_cont.comp continuous_snd).measurable.prodMk
    (reverse_cont.comp continuous_fst).measurable
  have H := splitCell_balance_density (M:=M) hn hν hg hε h
  dsimp only at H
  rw [← hx.map_eq,Measure.map_map hS hm,Measure.map_map (hR.comp hS) hm] at H
  exact H

end
end SlabHeat3D
