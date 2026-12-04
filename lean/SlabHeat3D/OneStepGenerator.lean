import SlabHeat3D.KickFaceCovariance
import SlabHeat3D.TransitTrialDrift

namespace SlabHeat3D
open MeasureTheory ProbabilityTheory Filter Set Function
open scoped NNReal Topology
noncomputable section
variable {n M : ℕ} [NeZero M] {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε)
include hν hg hε
local notation "G" => gibbs n M ν g ε
local notation "P" => preparedLaw n M ν g ε
local notation "γ" => reservoirNormals M

/-- The exact compensated short-window diffusion on the *original* bath,
tested by an arbitrary measurable square-integrable initial weight. -/
theorem physical_weighted_bath_diffusion {f A : Phase n M → ℝ} (hf : HasTemperateGrowth f)
    (hm : Measurable A) (hA : MemLp A 2 G) {d : ℝ} (hd : |d|≤2) :
    Tendsto (fun t : ℝ => ∫ z : PreparedSample n M,A z.1*
      ((f (bathOnlyState d z t)-f z.1-fderiv ℝ f z.1 (bathOnlyState d z t-z.1))/t) ∂P)
      (𝓝[>] (0:ℝ)) (𝓝 (∫ x,A x*(generator ν g ε d f x-fderiv ℝ f x (slabDrift ν g ε x)) ∂G)) := by
  let μ := (G).prod γ
  letI : IsProbabilityMeasure G := gibbs_probability hν hg hε
  letI : IsProbabilityMeasure γ := by unfold reservoirNormals; infer_instance
  let Q := frozenKickQuot f d
  let H := frozenKickHessian f d
  let a := fun p : Phase n M × (BathPort M → ℝ) => A p.1
  have ha : MemLp a 2 μ := hA.comp_measurePreserving measurePreserving_fst
  obtain ⟨hq,hH,B,hB,bh,bq⟩ := physical_kick_product_envelope hν hg hε hf d
  have h2 : MemLp H 2 μ := hB.mono' hH.aestronglyMeasurable (ae_of_all _ bh)
  have fin := ha.integrable_mul h2
  have lim : Tendsto (fun t : ℝ => ∫ p,a p*Q t p ∂μ) (𝓝[>] (0:ℝ)) (𝓝 (∫ p,a p*H p ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun p => ‖a p‖*B p) _ _ (ha.norm.integrable_mul hB)
    · exact ae_of_all _ fun p => (physical_frozen_kick_pointwise hf p.1 d p.2).const_mul (a p)
    · exact Eventually.of_forall fun t => ha.aestronglyMeasurable.mul (hq t).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0:ℝ)<1 by norm_num))] with t ht ht'
      apply ae_of_all; intro p; rw [norm_mul]; exact mul_le_mul_of_nonneg_left (bq p t ⟨ht,le_of_lt ht'⟩) (norm_nonneg _)
  have e : (∫ p,a p*H p ∂μ)=∫ x,A x*(generator ν g ε d f x-fderiv ℝ f x (slabDrift ν g ε x)) ∂G := by
    change (∫ p,a p*H p ∂(G).prod γ)=_
    rw [integral_prod (fun p => a p*H p) fin]; apply integral_congr_ae; apply ae_of_all; intro x
    change (∫ w,A x*H (x,w) ∂γ)=_
    rw [integral_const_mul]; exact congrArg (fun b : ℝ => A x*b) (physical_kick_face_diffusion (ν:=ν) (g:=g) (ε:=ε) hf x hd)
  rw [e] at lim
  apply lim.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  let t' : ℝ≥0 := ⟨t,le_of_lt ht⟩
  let V := scaledPortKick (n:=n) (M:=M) (portAmp d)
  let F := fun p : Phase n M × (BathPort M → ℝ) => (p.1,p.1+Real.sqrt t • V p.2)
  let K := fun y : Phase n M × Phase n M =>
    A y.1*((f y.2-f y.1-fderiv ℝ f y.1 (y.2-y.1))/t)
  have hv : Continuous V := by
    apply continuous_const.prodMk; apply continuous_pi; intro j
    dsimp only [V,scaledPortKick]; split_ifs <;> fun_prop
  have hmF : Measurable F := measurable_fst.prodMk (measurable_fst.add (measurable_const.smul (hv.measurable.comp measurable_snd)))
  have hmK : Measurable K := by
    have hD := ((hf.1.continuous_fderiv (by simp)).comp (continuous_fst (X:=Phase n M) (Y:=Phase n M))).clm_apply
      (continuous_snd.sub continuous_fst)
    exact (hm.comp measurable_fst).mul ((((hf.1.continuous.measurable.comp measurable_snd).sub
      (hf.1.continuous.measurable.comp measurable_fst)).sub hD.measurable).div_const t)
  have hl := physical_frozen_bath_pair_law (n:=n) (M:=M) hν hg hε (h:=t') ht d
  have hmap : HasLaw F (μ.map F) μ := ⟨hmF.aemeasurable,rfl⟩
  have eq := (hmap.integral_comp (f:=K) hmK.aestronglyMeasurable).trans (hl.integral_comp (f:=K) hmK.aestronglyMeasurable).symm
  apply Eq.trans _ eq
  apply integral_congr_ae; apply ae_of_all; intro p
  simp only [a,Q,frozenKickQuot,K,F,V,Function.comp_def,add_sub_cancel_left,map_smul,smul_eq_mul]

end
end SlabHeat3D
