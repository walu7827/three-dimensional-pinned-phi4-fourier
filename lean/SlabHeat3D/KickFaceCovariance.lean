import SlabHeat3D.KickGaussianLimit
import SlabHeat3D.TrajectoryGenerator
import Mathlib.Probability.Independence.Integration

namespace SlabHeat3D
open MeasureTheory ProbabilityTheory Filter Set Function
open scoped NNReal BigOperators ContDiff
noncomputable section
variable {n M : ℕ} [NeZero M]

private theorem port_expand (a w : BathPort M → ℝ) :
    scaledPortKick (n:=n) a w=∑ i : BathPort M,(a i*w i) • momentumDirection (heatSite i) := by
  classical
  ext j
  · simp [scaledPortKick,momentumDirection,Prod.fst_sum,Finset.sum_apply]
  · change _=(∑ i : BathPort M,(a i*w i) • momentumDirection (n:=n) (heatSite i)).2 j
    rw [Fintype.sum_prod_type,Fintype.sum_bool]
    simp only [scaledPortKick,Prod.snd_add,Pi.add_apply,Prod.snd_sum,Finset.sum_apply,
      Prod.smul_snd,Pi.smul_apply,smul_eq_mul,momentumDirection,heatSite,Bool.false_eq_true,if_false,if_true]
    have E (k : Fin (n+1)) (l : Face M → ℝ) :
        (∑ i : Face M, l i*(Pi.single (k,i) (1:ℝ) : Field n M) j)=if j.1=k then l j.2 else 0 := by
      rcases j with ⟨j,u⟩
      by_cases e : j=k
      · subst j; simp [Pi.single_apply]
      · simp [e]
    unfold left right
    rw [E,E]; ring

private theorem normal_eval_L2 (i : BathPort M) :
    MemLp (fun w : BathPort M → ℝ => w i) 2 (reservoirNormals M) :=
  (memLp_id_gaussianReal' (μ:=0) (v:=1) 2 (by simp)).comp_measurePreserving
    (measurePreserving_eval (fun _ : BathPort M => gaussianReal 0 1) i)

private theorem normal_eval_mean (i : BathPort M) :
    (∫ w : BathPort M → ℝ,w i ∂reservoirNormals M)=0 := by
  have hl := (measurePreserving_eval (fun _ : BathPort M => gaussianReal 0 1) i).hasLaw
  exact (hl.integral_comp (f:=id) measurable_id.aestronglyMeasurable).trans integral_id_gaussianReal

private theorem normal_eval_cov (i j : BathPort M) :
    (∫ w : BathPort M → ℝ,w i*w j ∂reservoirNormals M)=if i=j then 1 else 0 := by
  by_cases e : i=j
  · subst j; rw [if_pos rfl]
    have hl := (measurePreserving_eval (fun _ : BathPort M => gaussianReal 0 1) i).hasLaw
    have hv := variance_of_integral_eq_zero (μ:=gaussianReal 0 1) (X:=id) measurable_id.aemeasurable
      (integral_id_gaussianReal (μ:=0) (v:=1))
    simp_rw [←sq]
    exact (hl.integral_comp (f:=fun u : ℝ => u^2) (measurable_id.pow_const 2).aestronglyMeasurable).trans
      (hv.symm.trans variance_id_gaussianReal)
  · rw [if_neg e]
    have hh : iIndepFun (fun (i : BathPort M) (w : BathPort M → ℝ) => w i) (reservoirNormals M) :=
      iIndepFun_pi (X:=fun _ => id) (fun _ => aemeasurable_id)
    rw [(hh.indepFun e).integral_fun_mul_eq_mul_integral (measurable_pi_apply i).aestronglyMeasurable
      (measurable_pi_apply j).aestronglyMeasurable,normal_eval_mean,zero_mul]

/-- The first-order kick has zero reservoir mean against every deterministic
linear functional, at every fixed initial phase. -/
theorem physical_linear_kick_centered (d : ℝ) (L : Phase n M →L[ℝ] ℝ) :
    (∫ w,L (scaledPortKick (portAmp d) w) ∂reservoirNormals M)=0 := by
  letI : IsProbabilityMeasure (reservoirNormals M) := by unfold reservoirNormals; infer_instance
  have integr (i : BathPort M) : Integrable (fun w : BathPort M → ℝ => (portAmp d i*w i)*L (momentumDirection (heatSite i))) (reservoirNormals M) :=
    (((normal_eval_L2 i).integrable (by norm_num)).const_mul _).mul_const _
  simp_rw [port_expand,map_sum,map_smul,smul_eq_mul]
  rw [integral_finset_sum _ (fun i _ => integr i)]
  simp_rw [integral_mul_const,integral_const_mul,normal_eval_mean,mul_zero,zero_mul,Finset.sum_const_zero]

/-- The centered first-order reservoir term is integrable even for an
unbounded trial and an arbitrary Gibbs L² initial weight. -/
theorem physical_weighted_linear_kick {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε)
    {f A : Phase n M → ℝ} (hf : HasTemperateGrowth f) (hA : MemLp A 2 (gibbs n M ν g ε)) (d : ℝ) :
    let μ := (gibbs n M ν g ε).prod (reservoirNormals M)
    let F := fun p : Phase n M × (BathPort M → ℝ) => A p.1*fderiv ℝ f p.1 (scaledPortKick (portAmp d) p.2)
    Integrable F μ ∧ (∫ p,F p ∂μ)=0 := by
  intro μ F
  let G := gibbs n M ν g ε
  let γ := reservoirNormals M
  letI : IsProbabilityMeasure G := gibbs_probability hν hg hε
  letI : IsProbabilityMeasure γ := by dsimp [γ,reservoirNormals]; infer_instance
  let K := fun (i : BathPort M) (p : Phase n M × (BathPort M → ℝ)) =>
    (A p.1*momentumD (heatSite i) f p.1)*(portAmp d i*p.2 i)
  have integr (i : BathPort M) : Integrable (K i) μ := by
    have he := phase_direction_temperate hf (momentumDirection (heatSite i))
    have hj : MemLp (momentumD (heatSite i) f) 2 G := by
      apply (memLp_two_iff_integrable_sq he.1.continuous.measurable.aestronglyMeasurable).mpr
      simpa only [pow_two] using (physical_temperate_integrable hν hg hε (he.mul he)).1
    exact (hA.integrable_mul hj).mul_prod (((normal_eval_L2 i).integrable (by norm_num)).const_mul _)
  have eq (p) : F p=∑ i,K i p := by
    dsimp only [F,K]; rw [port_expand,map_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _; rw [map_smul,smul_eq_mul]; dsimp only [momentumD]; ring
  have hfin : Integrable F μ := (integrable_finset_sum _ (fun i _ => integr i)).congr
    (ae_of_all _ fun p => (eq p).symm)
  refine ⟨hfin,?_⟩
  rw [integral_prod F hfin]
  have hz (x : Phase n M) : (∫ w,F (x,w) ∂γ)=0 := by
    change (∫ w,A x*fderiv ℝ f x (scaledPortKick (portAmp d) w) ∂γ)=0
    rw [integral_const_mul,physical_linear_kick_centered, mul_zero]
  change (∫ x,∫ w,F (x,w) ∂γ ∂G)=0
  simp_rw [hz]; exact integral_zero _ _

private theorem bilinear_kick (a : BathPort M → ℝ)
    (A : Phase n M →L[ℝ] Phase n M →L[ℝ] ℝ) :
    (∫ w, A (scaledPortKick a w) (scaledPortKick a w) ∂reservoirNormals M)=
      ∑ i : BathPort M,a i^2*A (momentumDirection (heatSite i)) (momentumDirection (heatSite i)) := by
  classical
  let e := fun i : BathPort M => momentumDirection (n:=n) (heatSite i)
  let c := fun i j => (a i*a j)*A (e j) (e i)
  have term (w) : A (scaledPortKick a w) (scaledPortKick a w)=
      ∑ i,∑ j,c i j*(w i*w j) := by
    rw [port_expand]
    simp only [map_sum,ContinuousLinearMap.sum_apply,map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _
    dsimp only [c,e]; ring
  have integr (i j) : Integrable (fun w : BathPort M → ℝ => c i j*(w i*w j)) (reservoirNormals M) :=
    ((normal_eval_L2 i).integrable_mul (normal_eval_L2 j)).const_mul _
  simp_rw [term]
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => integr i j))]
  apply Finset.sum_congr rfl; intro i _
  rw [integral_finset_sum _ (fun j _ => integr i j)]
  simp_rw [integral_const_mul,normal_eval_cov]
  simp [mul_ite,c,e,pow_two]

private theorem second_eval {f : Phase n M → ℝ} (hf : HasTemperateGrowth f) (x v u : Phase n M) :
    fderiv ℝ (fun y => fderiv ℝ f y v) x u=fderiv ℝ (fderiv ℝ f) x u v := by
  have h := (hf.1.fderiv_right (m:=∞) (by simp)).differentiable (by simp)
  have he := (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp x (h x).hasFDerivAt
  change fderiv ℝ ((ContinuousLinearMap.apply ℝ ℝ v) ∘ fderiv ℝ f) x u=_
  rw [he.fderiv]; rfl

/-- The averaged half-Hessian of the actual kick is precisely the two
face diffusion terms of the microscopic generator. -/
theorem physical_kick_face_diffusion {ν g ε : ℝ} {f : Phase n M → ℝ} (hf : HasTemperateGrowth f) (x : Phase n M)
    {d : ℝ} (hd : |d|≤2) :
    let V := scaledPortKick (n:=n) (portAmp d)
    (∫ w,fderiv ℝ (fun y => fderiv ℝ f y (V w)) x (V w)/2 ∂reservoirNormals M)=
      generator ν g ε d f x-fderiv ℝ f x (slabDrift ν g ε x) := by
  intro V
  simp_rw [second_eval hf]
  rw [integral_div,bilinear_kick, Fintype.sum_prod_type,Fintype.sum_bool,
    generator_from_bath_amplitudes ν g ε d (by linarith [(abs_le.mp hd).1]) (by linarith [(abs_le.mp hd).2])]
  simp only [portAmp,heatSite,Bool.false_eq_true,if_false,if_true]
  have ee (i : Site n M) : momentumD i (momentumD i f) x=
      fderiv ℝ (fderiv ℝ f) x (momentumDirection i) (momentumDirection i) := second_eval hf x _ _
  simp only [ee,←Finset.mul_sum]
  ring

end
end SlabHeat3D
