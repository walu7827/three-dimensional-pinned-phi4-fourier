import SlabHeat3D.ReturnCut
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open scoped Matrix Interval
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "I" => Site n M
local notation "Quad" => J → J → ℂ
local notation "Root" => Matrix I I ℝ
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "unitSpring" => (zero_le_one : (0:ℝ)≤1)
local notation "W" => hartreeEnergyRoot n M hν unitSpring he hs
local notation "Ph" => Phase n M
local notation "G" => gibbs n M ν 1 ε

theorem return_integrated_measurable (U : Root) {A : ℝ → Quad}
    (m : ∀ a b,Measurable (fun η => A η a b)) (s : Set ℝ) (a b : J) :
    Measurable (fun η => integratedHessian s (fourthOutput U (A η)) (η/n) a b) := by
  have c (v : J → ℝ) : Continuous (fun t => oneCoefficientFlow U t v) :=
    continuous_iff_continuousAt.mpr fun t => (one_coefficient_flow_derivative U v t).continuousAt
  have h : Measurable (fun z : ℝ × ℝ => portPhase (z.1/n) z.2*fourthOutput U (A z.1) z.2 a b) := by
    apply Measurable.mul
    · unfold portPhase
      fun_prop
    simp only [fourthOutput,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    refine Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun j _ =>
      ((m _ _).comp measurable_fst).mul ?_
    refine Continuous.measurable ?_
    simp only [fourthSiteMatrix,fourthCrossMatrix,fourthPairMatrix,Pi.smul_apply,Pi.add_apply,
      smul_eq_mul,dotProduct]
    fun_prop
  exact (h.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict s)).measurable

theorem return_tail_measurable {A : ℝ → Quad} (m : ∀ a b,Measurable (fun η => A η a b))
    (T L : ℝ) :
    Measurable (fun η => sourceRead ν 1 ε T (η/n) (cutReturn W (A η) T L (η/n))) := by
  letI := gibbs_probability (n:=n) (M:=M) hν unitSpring he
  have h : Measurable (fun z : (ℝ × Ph) × ℝ =>
      (trueSource ν 1 ε z.2 z.1.2:ℂ)*portPhase (z.1.1/n) z.2) := by
    refine (Complex.continuous_ofReal.measurable.comp
      ((transition_source_measurable hν unitSpring he).comp
        (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))).mul ?_
    unfold portPhase
    fun_prop
  have a : Measurable (fun z : ℝ × Ph => oscillatorySource ν 1 ε T (z.1/n) z.2) :=
    (h.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict (Ioc 0 T))).measurable
  have b : Measurable (fun z : ℝ × Ph =>
      cutReturn W (A z.1) T L (z.1/n) (momentumReverse z.2)) := by
    unfold cutReturn fourthWick energyAppellTensor halfSlots
    refine Finset.measurable_fun_sum _ fun v _ => Measurable.mul ?_
      (measurable_const.mul ((return_integrated_measurable W m (Ioc L T) _ _).comp measurable_fst))
    exact Complex.continuous_ofReal.measurable.comp
      ((energy_appell_growth W (referenceGibbs W) v).1.continuous.measurable.comp
        (by unfold momentumReverse; fun_prop))
  exact (((a.mul b).stronglyMeasurable.integral_prod_right' (ν:=G)).measurable).div_const _

end
end SlabHeat3D
