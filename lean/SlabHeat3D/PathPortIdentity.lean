import SlabHeat3D.PortFubini
import SlabHeat3D.PortConvolution
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open ProbabilityTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory

variable {M : ℕ} [NeZero M]

omit [NeZero M] in
theorem path_port_measurable (o : BathPort M) {f : ℝ → ℝ} (hf : Continuous f)
    (t : ℝ) : Measurable (pathPort o f t) := by
  unfold pathPort intervalIntegral
  exact ((weighted_measurable o hf).stronglyMeasurable.integral_prod_left.sub
    (weighted_measurable o hf).stronglyMeasurable.integral_prod_left).measurable

theorem event_pair {A : Set (BathSample M)} (hA : MeasurableSet A)
    (v : BathL2 M) {x : BathSample M → ℝ} (e : ⇑v=ᵐ[bathLaw M] x) :
    ⟪((memLp_const (μ:=bathLaw M) (p:=2) (1:ℝ)).indicator hA).toLp _,v⟫_ℝ=
      ∫ w in A, x w ∂bathLaw M := by
  rw [L2.inner_def,←integral_indicator hA]
  apply integral_congr_ae
  filter_upwards [e,((memLp_const (μ:=bathLaw M) (p:=2) (1:ℝ)).indicator hA).coeFn_toLp]
    with w h k
  rw [h,k]
  change x w*A.indicator (fun _ => (1:ℝ)) w=A.indicator x w
  by_cases hw : w∈A <;> simp [hw]

theorem path_port_ae (o : BathPort M) {f : ℝ → ℝ} (hf : Continuous f)
    {t : ℝ} (a : 0≤t) : ⇑(weightedPort o f t)=ᵐ[bathLaw M] pathPort o f t := by
  have i := (Lp.memLp (weightedPort o f t)).integrable (by norm_num)
  have j : Integrable (pathPort o f t) (bathLaw M) := by
    simp_rw [show pathPort o f t=(fun w => ∫ r in Ioc 0 t, f r*portValue o r w) from
      funext fun _ => intervalIntegral.integral_of_le a]
    exact (weighted_fubini o hf t le_rfl).integral_prod_right
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (fun _ _ _ => i.integrableOn) (fun _ _ _ => j.integrableOn) ?_
  intro A hA _
  rw [←event_pair hA _ (Filter.EventuallyEq.refl _ _),weighted_port_test o hf]
  simp_rw [event_pair hA _ (port_l2_ae o _),pathPort,intervalIntegral.integral_of_le a]
  rw [←integral_integral_swap (weighted_fubini o hf t (Measure.restrict_le_self (s:=A)))]
  simp_rw [integral_const_mul]

theorem path_port_mem (o : BathPort M) {f : ℝ → ℝ} (hf : Continuous f)
    {t : ℝ} (a : 0≤t) : MemLp (pathPort o f t) 2 (bathLaw M) :=
  (Lp.memLp _).ae_eq (path_port_ae o hf a)

theorem path_port_pair (o p : BathPort M) {s t : ℝ}
    (F : BackwardResponse s) (G : BackwardResponse t) (a : 0≤s) (b : 0≤t) :
    (∫ w, pathPort o F.p s w * pathPort p G.p t w ∂bathLaw M)=
      if o=p then ∫ r in Ioc 0 (min s t), F.q r*G.q r else 0 := by
  rw [←weighted_port_pair o p F G a b,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [path_port_ae o F.cont a,path_port_ae p G.cont b] with w h k
  rw [h,k,real_inner_comm]
  rfl


end
end SlabHeat3D
