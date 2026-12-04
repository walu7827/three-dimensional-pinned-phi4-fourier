import SlabHeat3D.KickGaussian
/-! Exact change of measure for the actual drift-free increment over a
deterministic window in the interacting Gibbs preparation. -/
namespace SlabHeat3D
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
variable {n M : ℕ} [NeZero M]

def scaledPortKick (a w : BathPort M → ℝ) : Phase n M :=
  (0,fun j => (if j.1=0 then a (false,j.2)*w (false,j.2) else 0) +
    (if j.1=Fin.last n then a (true,j.2)*w (true,j.2) else 0))

omit [NeZero M] in
private theorem scaledKick_cont (a : BathPort M → ℝ) : Continuous (scaledPortKick (n:=n) a) := by
  apply continuous_const.prodMk; apply continuous_pi; intro j
  dsimp only [scaledPortKick]; split_ifs <;> fun_prop

private def tiltSum (a : BathPort M → ℝ) (x : Phase n M) (w : BathPort M → ℝ) :=
  ∑ i,(x.2 (heatSite i)*(a i*w i)-(a i*w i)^2/2)

omit [NeZero M] in
private theorem scaledKick_at (hn : 0<n) (a w : BathPort M → ℝ) (i : BathPort M) :
    (scaledPortKick (n:=n) a w).2 (heatSite i) = a i*w i := by
  have h : (0:Fin (n+1)) ≠ Fin.last n := by intro he; have := congrArg Fin.val he; change 0=n at this; omega
  rcases i with ⟨b,i⟩; cases b <;> simp [scaledPortKick,heatSite,left,right,h,Ne.symm h]

private theorem shift_energy (hn : 0<n) (ν g ε : ℝ) (a : BathPort M → ℝ) (w) (x : Phase n M) :
    energy ν g ε (x-scaledPortKick a w) = energy ν g ε x - tiltSum a x w := by
  let v := scaledPortKick (n:=n) a w
  let F := fun j : Site n M => x.2 j*v.2 j-v.2 j^2/2
  have hn' : (0:Fin (n+1))≠Fin.last n := by intro he; have := congrArg Fin.val he; change 0=n at this; omega
  have hf (j : Site n M) : friction j*F j = F j := by
    dsimp [friction,F,v,scaledPortKick]
    split_ifs <;> simp_all
  have hp : ∑ j,F j = tiltSum a x w := by
    have h := sum_friction F
    simp_rw [hf] at h
    rw [h]; unfold tiltSum; conv_rhs => rw [Fintype.sum_prod_type,Fintype.sum_bool]
    have hv (i : BathPort M) := scaledKick_at (n:=n) hn a w i
    have hL (i : Face M) := hv (false,i)
    have hR (i : Face M) := hv (true,i)
    simp only [heatSite,Bool.false_eq_true,if_false,if_true] at hL hR ⊢
    dsimp only [F,v]; simp_rw [hL,hR]; ring
  simp only [energy,hamiltonian,Prod.snd_sub,Prod.fst_sub,Pi.sub_apply]
  change (∑ j,(x.2 j-v.2 j)^2/2)+potential ν g ε (x.1-0) = _ - _
  rw [sub_zero,←hp,sub_eq_add_neg,add_right_comm (∑ s, x.2 s^2/2),←Finset.sum_neg_distrib,←Finset.sum_add_distrib]
  congr 1; apply Finset.sum_congr rfl; intro j _; dsimp only [F]; ring

private theorem gibbs_shift_test (hn : 0<n) (ν g ε : ℝ)
    (a w : BathPort M → ℝ) (F : Phase n M → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ x,F (x+scaledPortKick a w) ∂gibbs n M ν g ε) =
      ∫⁻ x,F x*ENNReal.ofReal (Real.exp (tiltSum a x w)) ∂gibbs n M ν g ε := by
  letI : (volume : Measure (Field n M)).IsAddHaarMeasure := isAddHaarMeasure_volume_pi _
  letI : (volume : Measure (Phase n M)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  let v := scaledPortKick (n:=n) a w
  let W := fun x : Phase n M => ENNReal.ofReal (weight ν g ε x.1 x.2/partition n M ν g ε)
  have hw : Measurable W := ((weight_continuous ν g ε).measurable.div_const _).ennreal_ofReal
  have ht : Measurable (fun x : Phase n M => ENNReal.ofReal (Real.exp (tiltSum a x w))) := by unfold tiltSum; fun_prop
  change (∫⁻ x,F (x+v) ∂volume.withDensity W) = _
  rw [lintegral_withDensity_eq_lintegral_mul _ hw (g:=fun x => F (x+v)) (hF.comp (measurable_id.add measurable_const)),
    gibbs,lintegral_withDensity_eq_lintegral_mul _ hw (g:=fun x => F x*ENNReal.ofReal (Real.exp (tiltSum a x w))) (hF.mul ht)]
  change (∫⁻ x,W x*F (x+v)) = (∫⁻ x,W x*(F x*ENNReal.ofReal (Real.exp (tiltSum a x w))))
  rw [← lintegral_sub_right_eq_self (fun x => W x*F (x+v)) v]
  apply lintegral_congr; intro x
  simp only [sub_add_cancel]
  have he := shift_energy hn ν g ε a w x
  have hw' : W (x-v) = W x*ENNReal.ofReal (Real.exp (tiltSum a x w)) := by
    rw [←ENNReal.ofReal_mul' (Real.exp_nonneg _)]
    change ENNReal.ofReal (Real.exp (-energy ν g ε (x-v))/_ ) = ENNReal.ofReal (Real.exp (-energy ν g ε x)/_*_)
    rw [he,neg_sub,sub_eq_add_neg,Real.exp_add]; congr 1; ring
  rw [hw']; ac_rfl


variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε)
include hν hg hε
local notation "P" => preparedLaw n M ν g ε
local notation "G" => gibbs n M ν g ε

omit hν hg hε [NeZero M] in
private theorem read_kick {h : ℝ≥0} (hh : 0<h) (d : ℝ) (z : PreparedSample n M) :
    bathOnlyState d z h =
      z.1+scaledPortKick (fun i => portAmp d i*Real.sqrt (h:ℝ)) (fun i => standardizedBath i 0 h z) := by
  unfold bathOnlyState
  apply congrArg (fun v : Phase n M => z.1+v)
  ext j <;> simp only [actualDrive,bathKick,faceRecord,scaledPortKick,Prod.fst_sub,Prod.snd_sub,Pi.sub_apply,Pi.zero_apply,sub_zero]
  have hne : Real.sqrt (h:ℝ)≠0 := ne_of_gt (Real.sqrt_pos.2 hh)
  simp only [standardizedBath,bathIncrement,portBrownian,portAmp,Bool.false_eq_true,if_false,if_true,
    zero_add,Real.toNNReal_zero,Real.toNNReal_coe]
  split_ifs <;> field_simp [hne] <;> ring

/-- The true initial phase and pure-bath endpoint jointly have the law
of a Gibbs state and that same state shifted by a fixed standard normal
reservoir vector scaled by √h. In particular the initial weight is retained. -/
theorem physical_frozen_bath_pair_law {h : ℝ≥0} (hh : 0<h) (d : ℝ) :
    let F := fun v : Phase n M × (BathPort M → ℝ) =>
      (v.1,v.1+Real.sqrt (h:ℝ) • scaledPortKick (portAmp d) v.2)
    HasLaw (fun z : PreparedSample n M => (z.1,bathOnlyState d z h))
      (((G).prod (reservoirNormals M)).map F) P := by
  let F := fun v : Phase n M × (BathPort M → ℝ) =>
    (v.1,v.1+Real.sqrt (h:ℝ) • scaledPortKick (portAmp d) v.2)
  have hm : Measurable F := measurable_fst.prodMk (measurable_fst.add
    (measurable_const.smul ((scaledKick_cont (portAmp d)).measurable.comp measurable_snd)))
  have hf : HasLaw F (((G).prod (reservoirNormals M)).map F) ((G).prod (reservoirNormals M)) :=
    ⟨hm.aemeasurable,rfl⟩
  have hl := prepared_reservoir_cell_law hν hg hε 0 hh
    ((preparedState_progMeasurable (n:=n) (M:=M) hν hg hε 0).stronglyAdapted.adapted 0)
    (preparedState_initial_law hν hg hε 0)
  apply (hf.comp hl).congr
  apply ae_of_all; intro z
  simp only [Function.comp_def,F,preparedState_zero hν hg hε,read_kick hh]
  congr 2
  ext j <;> simp only [scaledPortKick,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,Pi.zero_apply,smul_eq_mul,mul_zero]
  split_ifs <;> ring

/-- Exact reweighting of the original Gibbs law for a finite reservoir-only
window and every nonnegative measurable test. -/
theorem physical_bathOnly_reweight {h : ℝ≥0} (hh : 0<h) (hn : 0<n) (d : ℝ)
    (F : Phase n M → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ z, F (bathOnlyState d z h) ∂P) = ∫⁻ x,F x*ENNReal.ofReal (kickDensity d h x) ∂G := by
  let a := fun i : BathPort M => portAmp d i*Real.sqrt (h:ℝ)
  let w := fun z : PreparedSample n M => fun i => standardizedBath i 0 h z
  let x := preparedState (n:=n) (M:=M) ν g ε 0 0
  let H := fun z : Phase n M × (BathPort M → ℝ) => F (z.1+scaledPortKick a z.2)
  let μ := gibbs n M ν g ε
  let γ := reservoirNormals M
  letI : IsProbabilityMeasure μ := gibbs_probability hν hg hε
  letI : IsProbabilityMeasure γ := by dsimp [γ,reservoirNormals]; infer_instance
  have hl := prepared_reservoir_cell_law hν hg hε 0 hh
    ((preparedState_progMeasurable (n:=n) (M:=M) hν hg hε 0).stronglyAdapted.adapted 0) (preparedState_initial_law hν hg hε 0)
  have hm : Measurable H := hF.comp (measurable_fst.add ((scaledKick_cont a).measurable.comp measurable_snd))
  have ht : Measurable (Function.uncurry (fun (w : BathPort M → ℝ) (x : Phase n M) =>
      F x*ENNReal.ofReal (Real.exp (tiltSum a x w)))) :=
    (hF.comp measurable_snd).mul (by unfold tiltSum; fun_prop)
  have hsw := lintegral_lintegral_swap (μ:=γ) (ν:=μ) ht.aemeasurable
  calc
    _ = ∫⁻ z,H (x z,w z) ∂P := by
      apply lintegral_congr; intro z
      simp only [H,x,w,a,preparedState_zero hν hg hε,read_kick hh]
    _ = ∫⁻ z,H z ∂μ.prod γ := hl.lintegral_comp hm.aemeasurable
    _ = ∫⁻ v, ∫⁻ y,F (y+scaledPortKick a v) ∂μ ∂γ := lintegral_prod_symm H hm.aemeasurable
    _ = ∫⁻ v, ∫⁻ y,F y*ENNReal.ofReal (Real.exp (tiltSum a y v)) ∂μ ∂γ :=
      lintegral_congr (fun v => gibbs_shift_test hn ν g ε a v F hF)
    _ = _ := by
      rw [hsw]; apply lintegral_congr; intro y
      rw [lintegral_const_mul _ (by unfold tiltSum; fun_prop)]
      congr 1
      unfold tiltSum γ
      rw [reservoir_tilt_integral a (fun i => y.2 (heatSite i))]
      congr 1; unfold kickDensity; apply Finset.prod_congr rfl; intro i _
      dsimp [a]; rw [mul_pow,Real.sq_sqrt h.coe_nonneg,mul_comm]

/-- The actual pushforward measure has the stated density, including zero-sized
kicks at either face. The underlying position distribution is still interacting. -/
theorem physical_bathOnly_law {h : ℝ≥0} (hh : 0<h) (hn : 0<n) (d : ℝ) :
    HasLaw (fun z : PreparedSample n M => bathOnlyState d z h)
      ((G).withDensity (fun x => ENNReal.ofReal (kickDensity d h x))) P := by
  have hm : Measurable (fun z : PreparedSample n M => bathOnlyState d z h) := by
    simp_rw [read_kick hh]; apply measurable_fst.add
    apply (scaledKick_cont _).measurable.comp
    exact measurable_pi_lambda _ fun i => (bathIncrement_measurable i 0 h).div_const _
  have hr : Measurable (fun x : Phase n M => ENNReal.ofReal (kickDensity d h x)) := by
    unfold kickDensity kickFactor; fun_prop
  refine ⟨hm.aemeasurable,?_⟩; ext A hA
  have he := physical_bathOnly_reweight hν hg hε hh hn d (A.indicator 1) (measurable_const.indicator hA)
  rw [Measure.map_apply hm hA,withDensity_apply _ hA]
  have h1 : (fun z : PreparedSample n M => A.indicator (1 : Phase n M → ℝ≥0∞) (bathOnlyState d z h)) =
      ((fun z => bathOnlyState d z h) ⁻¹' A).indicator 1 := by funext z; by_cases hz : bathOnlyState d z h ∈ A <;> simp [Set.indicator,hz]
  have h2 : (fun y : Phase n M => A.indicator (1 : Phase n M → ℝ≥0∞) y*ENNReal.ofReal (kickDensity d h y)) =
      A.indicator (fun y => ENNReal.ofReal (kickDensity d h y)) := by funext y; by_cases hy : y∈A <;> simp [Set.indicator,hy]
  rw [h1,h2,lintegral_indicator (hm hA),lintegral_indicator hA] at he
  simpa only [Pi.one_apply,lintegral_one,Measure.restrict_apply_univ] using he


end
end SlabHeat3D
