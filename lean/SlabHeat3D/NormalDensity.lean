import SlabHeat3D.GibbsProduct
import SlabHeat3D.NativeLegs
import SlabHeat3D.OrderedDecay
import SlabHeat3D.BathLagBalance
import SlabHeat3D.EnergyNormal
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open ProbabilityTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory

variable {ι : Type*} [Fintype ι]

def unitWeight (x : ι → ℝ) :=
  ((Real.sqrt (2*Real.pi))⁻¹)^Fintype.card ι*Real.exp (-(x ⬝ᵥ x)/2)

theorem unit_weight_continuous : Continuous (unitWeight (ι:=ι)) := by
  unfold unitWeight dotProduct
  fun_prop

theorem unit_weight_pos (x : ι → ℝ) : 0<unitWeight x := by
  unfold unitWeight
  positivity

/-- Product normal density with the normalization retained. -/
theorem unit_normal_density :
    Measure.pi (fun _ : ι => gaussianReal 0 1)=
      volume.withDensity (fun x => ENNReal.ofReal (unitWeight x)) := by
  classical
  have e (x : ι → ℝ) : unitWeight x=∏ i, gaussianPDFReal 0 1 (x i) := by
    simp only [unitWeight,gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero,Finset.prod_mul_distrib,
      Finset.prod_const,Finset.card_univ,←Real.exp_sum,←Finset.sum_neg_distrib,neg_div,
      Finset.sum_div,dotProduct,sq]
  apply Measure.pi_eq
  intro T hT
  have hi : Integrable (unitWeight (ι:=ι)) (Measure.pi fun _ => volume) := by
    rw [show unitWeight=(fun x : ι → ℝ => ∏ i, gaussianPDFReal 0 1 (x i)) from funext e]
    exact Integrable.fintype_prod (μ:=fun _ => volume) fun _ => integrable_gaussianPDFReal 0 1
  rw [withDensity_apply _ (MeasurableSet.univ_pi hT)]
  change (∫⁻ x, ENNReal.ofReal (unitWeight x)
    ∂(Measure.pi (fun _ : ι => volume)).restrict (Set.univ.pi T))=_
  rw [←ofReal_integral_eq_lintegral_ofReal hi.restrict (ae_of_all _ fun x => (unit_weight_pos x).le),
    Measure.restrict_pi_pi]
  simp_rw [e]
  rw [show (∫ x, (∏ i, gaussianPDFReal 0 1 (x i)) ∂Measure.pi (fun i => (volume : Measure ℝ).restrict (T i)))=
    ∏ i,∫ x in T i,gaussianPDFReal 0 1 x from integral_fintype_prod_eq_prod _]
  rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg (gaussianPDFReal_nonneg _ _))]
  exact Finset.prod_congr rfl fun i _ => (gaussianReal_apply_eq_integral 0 one_ne_zero (T i)).symm

theorem map_weight {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) {f : α → β} (m : Measurable f) {g : β → ℝ≥0∞} (h : Measurable g) :
    (μ.withDensity (fun x => g (f x))).map f=(μ.map f).withDensity g := by
  ext s hs
  rw [Measure.map_apply m hs,withDensity_apply _ (m hs),withDensity_apply _ hs,setLIntegral_map hs h m]

variable [DecidableEq ι]

theorem split_energy_normal :
    MeasurePreserving (fun x : EuclideanSpace ℝ (ι ⊕ ι) =>
      ((fun i => x (.inl i)),fun i => x (.inr i))) (energyNormal (ι ⊕ ι))
      ((Measure.pi fun _ => gaussianReal 0 1).prod (Measure.pi fun _ => gaussianReal 0 1)) := by
  have h : MeasurePreserving (MeasurableEquiv.toLp 2 ((ι ⊕ ι) → ℝ))
      (Measure.pi fun _ => gaussianReal 0 1) (energyNormal (ι ⊕ ι)) := by
    refine ⟨MeasurableEquiv.measurable _,?_⟩
    rw [energyNormal,multivariateGaussian_zero_one]
    exact map_pi_eq_stdGaussian
  exact (measurePreserving_sumPiEquivProdPi (fun _ : ι ⊕ ι => gaussianReal 0 1)).comp (h.symm _)


end
end SlabHeat3D
