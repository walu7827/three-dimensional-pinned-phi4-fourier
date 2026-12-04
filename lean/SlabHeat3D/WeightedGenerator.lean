import SlabHeat3D.OneStepGenerator
import SlabHeat3D.TrialGeneratorGrowth

namespace SlabHeat3D
open MeasureTheory ProbabilityTheory Filter Set Function
open scoped NNReal Topology
noncomputable section
variable {n M : ℕ} [NeZero M] {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε)
include hν hg hε
local notation "G" => gibbs n M ν g ε
local notation "P" => preparedLaw n M ν g ε
local notation "γ" => reservoirNormals M

private theorem transport {h : ℝ≥0} (hh : 0<h) (d : ℝ) {K : Phase n M × Phase n M → ℝ} (hm : Measurable K) :
    let y := fun z : PreparedSample n M => (z.1,bathOnlyState d z h)
    let F := fun p : Phase n M × (BathPort M → ℝ) => (p.1,p.1+Real.sqrt (h:ℝ) • scaledPortKick (portAmp d) p.2)
    (Integrable (K ∘ y) P ↔ Integrable (K ∘ F) ((G).prod γ)) ∧
      (∫ z,K (y z) ∂P)=∫ p,K (F p) ∂(G).prod γ := by
  intro y F
  have hv : Continuous (scaledPortKick (n:=n) (M:=M) (portAmp d)) := by
    apply continuous_const.prodMk; apply continuous_pi; intro j
    dsimp only [scaledPortKick]; split_ifs <;> fun_prop
  have hF : Measurable F := measurable_fst.prodMk (measurable_fst.add (measurable_const.smul (hv.measurable.comp measurable_snd)))
  have hy := physical_frozen_bath_pair_law (n:=n) (M:=M) hν hg hε hh d
  have hl : HasLaw F (((G).prod γ).map F) ((G).prod γ) := ⟨hF.aemeasurable,rfl⟩
  have hi {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {m : Measure (Phase n M × Phase n M)}
      {X : Ω → Phase n M × Phase n M} (H : HasLaw X m μ) :
      Integrable (K ∘ X) μ ↔ Integrable K m := by
    rw [←H.map_eq]; exact (integrable_map_measure hm.aestronglyMeasurable H.aemeasurable).symm
  exact ⟨(hi hy).trans (hi hl).symm,(hy.integral_comp hm.aestronglyMeasurable).trans (hl.integral_comp hm.aestronglyMeasurable).symm⟩

/-- On the actual finite slab, the weak short-time action of the microscopic
transition on an unbounded temperate trial equals the prescribed generator
against every measurable Gibbs L² initial weight. -/
theorem physical_weighted_generator_limit {f A : Phase n M → ℝ} (hf : HasTemperateGrowth f)
    (hm : Measurable A) (hA : MemLp A 2 G) {d : ℝ} (hd : |d|≤2) :
    Tendsto (fun t : ℝ => ∫ z : PreparedSample n M,A z.1*((f (microPath ν g ε d z t)-f z.1)/t) ∂P)
      (𝓝[>] (0:ℝ)) (𝓝 (∫ x,A x*generator ν g ε d f x ∂G)) := by
  let μ := (G).prod γ
  letI : IsProbabilityMeasure γ := by unfold reservoirNormals; infer_instance
  let a := fun z : PreparedSample n M => A z.1
  have ha : MemLp a 2 P := hA.comp_measurePreserving measurePreserving_fst
  let L := generator ν g ε d f
  let b := fun x => fderiv ℝ f x (slabDrift ν g ε x)
  have hL := physical_trial_generator_temperate ν g ε d hf
  have hb := physical_trial_drift_temperate ν g ε hf
  have ib := hA.integrable_mul (physical_trial_L2 hν hg hε hb)
  have iD := hA.integrable_mul (physical_trial_L2 hν hg hε (hL.sub hb))
  have h1 := physical_trial_weighted_drift hν hg hε hf ha hd
  have h2 := physical_weighted_bath_diffusion hν hg hε hf hm hA hd
  have e0 : (∫ z : PreparedSample n M,a z*b z.1 ∂P)=∫ x,A x*b x ∂G :=
    prepared_initial_law.integral_comp (f:=fun x => A x*b x) (hm.mul hb.1.continuous.measurable).aestronglyMeasurable
  have e1 : (∫ x,A x*b x ∂G)+(∫ x,A x*(L x-b x) ∂G)=∫ x,A x*L x ∂G := by
    rw [←integral_add (f:=fun x => A x*b x) (g:=fun x => A x*(L x-b x)) ib iD]
    apply integral_congr_ae; exact ae_of_all _ (fun x => by ring)
  have h := h1.add h2
  change Tendsto _ _ (𝓝 ((∫ z : PreparedSample n M,a z*b z.1 ∂P)+(∫ x,A x*(L x-b x) ∂G))) at h
  rw [e0,e1] at h
  apply h.congr'
  obtain ⟨B,hB,_,hBnd⟩ := physical_trial_drift_envelope hν hg hε hf
  obtain ⟨hq,_,E,hE,_,he⟩ := physical_kick_product_envelope hν hg hε hf d
  have hA' : MemLp (fun p : Phase n M × (BathPort M → ℝ) => A p.1) 2 μ := hA.comp_measurePreserving measurePreserving_fst
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0:ℝ)<1 by norm_num))] with t ht ht'
  have ht0 : 0<t := ht
  have hw : t ∈ Ioc (0:ℝ) 1 := ⟨ht0,le_of_lt ht'⟩
  let t' : ℝ≥0 := ⟨t,ht0.le⟩
  let C := fun z : PreparedSample n M => a z*((f (microPath ν g ε d z t)-f (bathOnlyState d z t))/t)
  let K := fun y : Phase n M × Phase n M => A y.1*((f y.2-f y.1-fderiv ℝ f y.1 (y.2-y.1))/t)
  let N := fun y : Phase n M × Phase n M => A y.1*(fderiv ℝ f y.1 (y.2-y.1)/t)
  let y := fun z : PreparedSample n M => (z.1,bathOnlyState d z t)
  let F := fun p : Phase n M × (BathPort M → ℝ) => (p.1,p.1+Real.sqrt t • scaledPortKick (portAmp d) p.2)
  have hmD := ((hf.1.continuous_fderiv (by simp)).comp (continuous_fst (X:=Phase n M) (Y:=Phase n M))).clm_apply (continuous_snd.sub continuous_fst)
  have hK : Measurable K := (hm.comp measurable_fst).mul ((((hf.1.continuous.measurable.comp measurable_snd).sub
      (hf.1.continuous.measurable.comp measurable_fst)).sub hmD.measurable).div_const t)
  have hN : Measurable N := (hm.comp measurable_fst).mul (hmD.measurable.div_const t)
  have trK := transport hν hg hε (h:=t') ht0 d hK
  have trN := transport hν hg hε (h:=t') ht0 d hN
  have eqK (p) : K (F p)=A p.1*frozenKickQuot f d t p := by
    simp only [K,F,frozenKickQuot,add_sub_cancel_left,map_smul,smul_eq_mul]
  let Z := fun p : Phase n M × (BathPort M → ℝ) => A p.1*fderiv ℝ f p.1 (scaledPortKick (portAmp d) p.2)
  have eqN (p) : N (F p)=(Real.sqrt t/t)*Z p := by
    simp only [N,F,Z,add_sub_cancel_left,map_smul,smul_eq_mul]; ring
  obtain ⟨iZ,zZ⟩ := physical_weighted_linear_kick hν hg hε hf hA d
  have iQ := hA'.integrable_mul (hE.mono' (hq t).aestronglyMeasurable (ae_of_all _ fun p => he p t hw))
  have iK : Integrable (K ∘ y) P := trK.1.mpr (iQ.congr (ae_of_all _ fun p => (eqK p).symm))
  have iN : Integrable (N ∘ y) P := trN.1.mpr ((iZ.const_mul (Real.sqrt t/t)).congr (ae_of_all _ fun p => (eqN p).symm))
  have zN : (∫ z,N (y z) ∂P)=0 := by
    apply trN.2.trans; change (∫ p,N (F p) ∂μ)=0
    simp_rw [eqN]; rw [integral_const_mul]; change _*(∫ p,Z p ∂μ)=0; rw [show (∫ p,Z p ∂μ)=0 from zZ,mul_zero]
  have iC : Integrable C P := by
    apply ha.integrable_mul (hB.mono' _ (ae_of_all _ fun z => hBnd z d hd t hw))
    exact (((hf.1.continuous.measurable.comp (microPath_measurable_at hν hg hε d t)).sub
      (hf.1.continuous.measurable.comp (bathOnlyState_measurable d t))).div_const t).aestronglyMeasurable
  change (∫ z,C z ∂P)+(∫ z,K (y z) ∂P)=_
  calc
    _ = ((∫ z,C z ∂P)+(∫ z,K (y z) ∂P))+(∫ z,N (y z) ∂P) := by rw [zN,add_zero]
    _ = ∫ z,(C z+K (y z))+N (y z) ∂P := by
      rw [integral_add (f:=fun z => C z+K (y z)) (g:=fun z => N (y z)) (iC.add iK) iN,
        integral_add (f:=C) (g:=fun z => K (y z)) iC iK]
    _ = _ := by apply integral_congr_ae; apply ae_of_all; intro z; dsimp only [C,K,N,y,a]; ring

end
end SlabHeat3D
