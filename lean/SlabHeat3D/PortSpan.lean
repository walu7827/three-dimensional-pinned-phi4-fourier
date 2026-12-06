import SlabHeat3D.GaussianLimitL2
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open ProbabilityTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory

variable {M : ℕ} [NeZero M]

theorem port_finite_gaussian (o : BathPort M) (s : Finset ℝ) (c : ℝ → ℝ) :
    HasGaussianLaw (fun w => ∑ r ∈ s, c r*portValue o r w) (bathLaw M) := by
  classical
  let T := s.image Real.toNNReal
  let j : (r : s) → T := fun r => ⟨r.val.toNNReal,Finset.mem_image_of_mem _ r.property⟩
  let L : (T → ℝ) →L[ℝ] ℝ :=
    { toFun := fun x => ∑ r : s, c r.val*x (j r)
      map_add' := by intros; simp [mul_add,Finset.sum_add_distrib]
      map_smul' := by intros; simp [Finset.mul_sum,mul_left_comm]
      cont := by fun_prop }
  have h := ((bathPath_isBrownian o).toIsPreBrownian.isGaussianProcess.hasGaussianLaw T).map L
  change HasGaussianLaw (fun w => ∑ r : s, c r.val*portValue o r.val w) (bathLaw M) at h
  simpa only [←Finset.sum_attach s (fun r => c r*portValue o r _)] using h

def portSpan (o : BathPort M) := Submodule.span ℝ (Set.range (portL2 o))

theorem port_span_law (o : BathPort M) {x : BathL2 M} (hx : x∈portSpan o) :
    HasGaussianLaw (⇑x) (bathLaw M) ∧ (∫ w, x w ∂bathLaw M)=0 := by
  obtain ⟨c,h⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hx
  unfold Finsupp.sum at h
  subst x
  have e := l2_sum_ae (μ:=bathLaw M) c.support (fun r => c r • portL2 o r)
    (fun r w => c r*portValue o r w) (fun r => by
      filter_upwards [Lp.coeFn_smul (c r) (portL2 o r),port_l2_ae o r] with w a b
      rw [a,Pi.smul_apply,smul_eq_mul,b])
  refine ⟨(port_finite_gaussian o c.support c).congr e.symm,?_⟩
  rw [integral_congr_ae e,integral_finset_sum _ (fun r _ =>
    ((port_value_mem o r).integrable (by norm_num)).const_mul (c r))]
  simp_rw [integral_const_mul,port_value_mean,mul_zero,Finset.sum_const_zero]

theorem closed_port_law (o : BathPort M) {x : BathL2 M}
    (hx : x∈(portSpan o).topologicalClosure) : HasGaussianLaw (⇑x) (bathLaw M) := by
  obtain ⟨y,hy,lim⟩ := mem_closure_iff_seq_limit.mp
    (show x∈closure (portSpan o : Set (BathL2 M)) from hx)
  constructor
  rw [gaussian_l2_limit lim (fun n => (port_span_law o (hy n)).1)
    (fun n => (port_span_law o (hy n)).2)]
  infer_instance


end
end SlabHeat3D
