import SlabHeat3D.IndependentLabels
namespace SlabHeat3D
open Finset MeasureTheory ProbabilityTheory Filter Set
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Interval Real Topology NNReal ENNReal InnerProductSpace ProbabilityTheory Matrix

variable {α X Y : Type*} [Fintype α] [DecidableEq α] [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {F : α → X → ℝ} {G : α → Y → ℝ}

theorem NormalBlock.label_integrable (h : NormalBlock μ F) (s : Finset α) :
    Integrable (fun x => labelProduct F x s) μ := by
  by_cases z : s=∅
  · simp [z,labelProduct]
  have a (i : α) : HasGaussianLaw (F i) μ := by
    simpa [Pi.single_apply,ite_mul] using h.gaussian (Pi.single i 1)
  have p := MemLp.prod (s:=s) (p:=fun _ => (s.card:ℝ≥0∞))
    (fun i _ => (a i).memLp (by simp))
  have c : (s.card:ℝ≥0∞)≠0 := by exact_mod_cast (card_pos.mpr (nonempty_iff_ne_empty.mpr z)).ne'
  rw [sum_const,nsmul_eq_mul,ENNReal.mul_inv_cancel c (by simp),inv_one] at p
  have e : (fun x => labelProduct F x s)=∏ i ∈ s,F i := by funext x; simp [labelProduct,prod_apply]
  rw [e]
  exact memLp_one_iff_integrable.mp p

omit [DecidableEq α] in
theorem NormalBlock.equal_moments (h : NormalBlock μ F) (g : NormalBlock ν G)
    (p : ∀ i j,(∫ x,F i x*F j x ∂μ)=∫ y,G i y*G j y ∂ν) :
    labelMoment μ F=labelMoment ν G := by
  have e := h.map_eq g p
  funext s
  let f := fun v : α → ℝ => ∏ i ∈ s,v i
  have m : Measurable f := Finset.measurable_fun_prod _ fun i _ => measurable_pi_apply i
  have a := integral_map (measurable_pi_lambda _ h.meas).aemeasurable
    (m.aestronglyMeasurable (μ:=μ.map (fun x i => F i x)))
  have b := integral_map (measurable_pi_lambda _ g.meas).aemeasurable
    (m.aestronglyMeasurable (μ:=ν.map (fun y i => G i y)))
  rw [e] at a
  exact a.symm.trans b

end
end SlabHeat3D
