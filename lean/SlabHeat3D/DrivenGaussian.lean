import SlabHeat3D.PortSpan
import SlabHeat3D.DrivenCovariance
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open ProbabilityTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory

variable {M : ℕ} [NeZero M]

theorem weighted_port_mem_span (o : BathPort M) {f : ℝ → ℝ} (hf : Continuous f) (t : ℝ) :
    weightedPort o f t ∈ (portSpan o).topologicalClosure := by
  let S := (portSpan o).topologicalClosure
  letI : IsClosed (S : Set (BathL2 M)) := (portSpan o).isClosed_topologicalClosure
  letI : CompleteSpace S := IsClosed.completeSpace_coe
  have m (r : ℝ) : f r • portL2 o r ∈ S :=
    S.smul_mem _ ((portSpan o).le_topologicalClosure
      (Submodule.subset_span (Set.mem_range_self r)))
  let g : ℝ → S := fun r => ⟨_,m r⟩
  have c : Continuous g := (hf.smul (port_l2_continuous o)).subtype_mk m
  have e := S.subtypeL.intervalIntegral_comp_comm (c.intervalIntegrable (μ:=volume) 0 t)
  change (∫ r in (0:ℝ)..t, f r • portL2 o r)=S.subtypeL _ at e
  unfold weightedPort
  rw [e]
  exact Subtype.property _

theorem path_port_gaussian {ι : Type*} [Fintype ι] (o : BathPort M)
    (f : ι → ℝ → ℝ) (hf : ∀ i, Continuous (f i)) (t : ι → ℝ) (ht : ∀ i, 0≤t i)
    (c : ι → ℝ) :
    HasGaussianLaw (fun w => ∑ i, c i*pathPort o (f i) (t i) w) (bathLaw M) := by
  let v := fun i => c i • weightedPort o (f i) (t i)
  have m : (∑ i, v i) ∈ (portSpan o).topologicalClosure :=
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (weighted_port_mem_span o (hf i) _)
  apply (closed_port_law o m).congr
  apply l2_sum_ae univ v (fun i w => c i*pathPort o (f i) (t i) w)
  intro i
  filter_upwards [Lp.coeFn_smul (c i) (weightedPort o (f i) (t i)),
    path_port_ae o (hf i) (ht i)] with w a b
  unfold v
  rw [a,Pi.smul_apply,smul_eq_mul,b]

variable {n : ℕ}
local notation "I" => Site n M

/-- The common noise is jointly Gaussian for arbitrary labelled
observations. Each complete port path is used as one independent input. -/
theorem driven_gaussian {ι : Type*} [Fintype ι] (V : Matrix I I ℝ)
    (i : ι → I) (t : ι → ℝ) (ht : ∀ k, 0≤t k) (c : ι → ℝ) :
    HasGaussianLaw (fun w => ∑ k, c k*drivenPosition V (i k) (t k) w) (bathLaw M) := by
  let X := fun (o : BathPort M) (w : BathSample M) =>
    ∑ k, c k*drivenPort V (i k) o (t k) w
  have g (o : BathPort M) : HasGaussianLaw (X o) (bathLaw M) :=
    path_port_gaussian o _ (fun k => (pp_continuous V (i k) (heatSite o)).comp
      (continuous_const.sub continuous_id)) t ht c
  have m (o : BathPort M) : Measurable (X o) :=
    Finset.measurable_fun_sum _ fun k _ => measurable_const.mul
      (path_port_measurable o ((pp_continuous V (i k) (heatSite o)).comp
        (continuous_const.sub continuous_id)) _)
  have d : iIndepFun X (bathLaw M) := by
    let Y := fun (o : BathPort M) (v : ℝ≥0 → ℝ) => X o (fun _ => v)
    have a (o : BathPort M) : Measurable (Y o) :=
      (m o).comp (measurable_pi_lambda _ fun _ => measurable_id)
    exact iIndepFun_pi (μ:=fun _ : BathPort M => gaussianLimit) (fun o => (a o).aemeasurable)
  have h := (d.hasGaussianLaw_sum g).smul (Real.sqrt 2)
  apply h.congr
  refine ae_of_all _ fun w => ?_
  simp only [Pi.smul_apply,smul_eq_mul,Finset.sum_apply,X,drivenPosition]
  rw [Finset.sum_comm,Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [←Finset.mul_sum,mul_left_comm]


end
end SlabHeat3D
