import SlabHeat3D.HartreeDrive
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open ProbabilityTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M

theorem driven_mem (V : Matrix I I ℝ) (i : I) {t : ℝ} (a : 0≤t) :
    MemLp (drivenPosition V i t) 2 (bathLaw M) :=
  (memLp_finset_sum univ fun o _ => driven_port_mem V i o a).const_mul _

theorem driven_mean (V : Matrix I I ℝ) (i : I) {t : ℝ} (a : 0≤t) :
    (∫ w, drivenPosition V i t w ∂bathLaw M)=0 := by
  unfold drivenPosition
  rw [integral_const_mul,integral_finset_sum _ (fun o _ =>
    (driven_port_mem V i o a).integrable (by norm_num))]
  have k (o : BathPort M) : (∫ w, drivenPort V i o t w ∂bathLaw M)=0 :=
    path_port_mean o ((pp_continuous V i (heatSite o)).comp
      (continuous_const.sub continuous_id)) a
  simp [k]

variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg he hs

theorem driven_pair (i j : I) {s t : ℝ} (a : 0≤s) (b : 0≤t) :
    (∫ w, drivenPosition U i s w*drivenPosition U j t w ∂bathLaw M)=
      2*(∫ r in Ioc 0 (min s t), ∑ o : BathPort M,
        qpLeg U (s-r) i (heatSite o)*qpLeg U (t-r) j (heatSite o)) := by
  have k (o p : BathPort M) :
      Integrable (fun w => drivenPort U i o s w*drivenPort U j p t w) (bathLaw M) :=
    (driven_port_mem U i o a).integrable_mul (driven_port_mem U j p b)
  have d (o : BathPort M) : Integrable (fun r =>
      qpLeg U (s-r) i (heatSite o)*qpLeg U (t-r) j (heatSite o))
      (volume.restrict (Ioc 0 (min s t))) :=
    (((qp_continuous U i (heatSite o)).comp (continuous_const.sub continuous_id)).mul
      ((qp_continuous U j (heatSite o)).comp (continuous_const.sub continuous_id))).integrableOn_Ioc
  have e (x y : ℝ) : √2*x*(√2*y)=2*(x*y) := by
    rw [mul_mul_mul_comm,Real.mul_self_sqrt (by norm_num : (0:ℝ)≤2)]
  unfold drivenPosition
  simp_rw [e,integral_const_mul]
  congr 1
  simp_rw [Finset.sum_mul,Finset.mul_sum]
  rw [integral_finset_sum _ (fun o _ => integrable_finset_sum _ (fun p _ => k o p)),
    integral_finset_sum _ (fun o _ => d o)]
  apply Finset.sum_congr rfl
  intro o _
  rw [integral_finset_sum _ (fun p _ => k o p)]
  simp_rw [driven_port_pair hν hg he hs _ _ _ _ a b]
  simp

/-- The noise contribution to the finite slab lag is now an expectation
of two explicit continuous-path functions of the specified bath sample. -/
theorem field_driven_covariance (i j : I) {s t : ℝ} (a : 0≤s) (b : 0≤t) :
    (∫ x, x (s,i)*x (t,j) ∂lagFieldLaw hν hg he hs)=
      initialReading U s i ⬝ᵥ initialReading U t j+
      ∫ w, drivenPosition U i s w*drivenPosition U j t w ∂bathLaw M := by
  rw [driven_pair hν hg he hs i j a b]
  exact (field_bath_covariance hν hg he hs a b i j).2


end
end SlabHeat3D
