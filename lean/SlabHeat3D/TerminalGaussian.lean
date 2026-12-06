import SlabHeat3D.TerminalPort
namespace SlabHeat3D
open Finset MeasureTheory ProbabilityTheory Filter Set
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Interval Real Topology NNReal ENNReal InnerProductSpace ProbabilityTheory Matrix

variable {M : ℕ} [NeZero M] {t : ℝ}
namespace TerminalResponse
variable (F G : TerminalResponse t)

omit [NeZero M] in
theorem sample_meas (o : BathPort M) : Measurable (F.sample o) :=
  (measurable_const.mul (port_value_measurable o t)).add (path_port_measurable o F.cont t)

theorem vector_ae (o : BathPort M) (ht : 0≤t) :
    ⇑(F.vector o)=ᵐ[bathLaw M] F.sample o := by
  filter_upwards [Lp.coeFn_add (F.q t • portL2 o t) (weightedPort o F.p t),
    Lp.coeFn_smul (F.q t) (portL2 o t),port_l2_ae o t,path_port_ae o F.cont ht] with w a b c d
  rw [vector,a,Pi.add_apply,b,Pi.smul_apply,smul_eq_mul,c,d,sample]

theorem sample_mem (o : BathPort M) (ht : 0≤t) : MemLp (F.sample o) 2 (bathLaw M) :=
  (Lp.memLp _).ae_eq (F.vector_ae o ht)

theorem sample_mean (o : BathPort M) (ht : 0≤t) :
    (∫ w,F.sample o w ∂bathLaw M)=0 := by
  unfold sample
  rw [integral_add (((port_value_mem o t).integrable (by norm_num)).const_mul _)
    ((path_port_mem o F.cont ht).integrable (by norm_num)),integral_const_mul,port_value_mean,
    path_port_mean o F.cont ht,mul_zero,add_zero]

theorem sample_pair (o p : BathPort M) (ht : 0≤t) :
    (∫ w,F.sample o w*G.sample p w ∂bathLaw M)=
      if o=p then ∫ r in (0:ℝ)..t,F.q r*G.q r else 0 := by
  rw [←F.vector_pair G o p ht,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [F.vector_ae o ht,G.vector_ae p ht] with w a b
  rw [a,b,real_inner_comm]
  rfl

theorem sample_gaussian {ι : Type*} [Fintype ι] (R : ι → TerminalResponse t)
    (o : BathPort M) (ht : 0≤t) (c : ι → ℝ) :
    HasGaussianLaw (fun w => ∑ i,c i*(R i).sample o w) (bathLaw M) := by
  let v := fun i => c i • (R i).vector o
  let S := (portSpan o).topologicalClosure
  have a : portL2 o t ∈ S :=
    (portSpan o).le_topologicalClosure (Submodule.subset_span (Set.mem_range_self t))
  have m : (∑ i,v i) ∈ S := Submodule.sum_mem _ fun i _ =>
    S.smul_mem _ (S.add_mem (S.smul_mem _ a) (weighted_port_mem_span o (R i).cont t))
  apply (closed_port_law o m).congr
  apply l2_sum_ae univ v (fun i w => c i*(R i).sample o w)
  intro i
  filter_upwards [Lp.coeFn_smul (c i) ((R i).vector o),(R i).vector_ae o ht] with w h e
  rw [show v i=c i • (R i).vector o from rfl,h,Pi.smul_apply,smul_eq_mul,e]

end TerminalResponse

end
end SlabHeat3D
