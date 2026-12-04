import SlabHeat3D.NormalBlock
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open ProbabilityTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory

variable {Ω Ω' ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [Fintype ι]
    {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem gaussian_pull {f : Ω → ℝ} (m : Measurable f) (h : HasGaussianLaw f μ)
    {g : Ω' → Ω} (p : MeasurePreserving g ν μ) : HasGaussianLaw (f ∘ g) ν := by
  constructor
  rw [←Measure.map_map m p.measurable,p.map_eq]
  exact h.isGaussian_map

namespace NormalBlock
variable {X : ι → Ω → ℝ} {Y : ι → Ω' → ℝ}

theorem independent_sum (h : NormalBlock μ X) (k : NormalBlock ν Y) :
    NormalBlock (μ.prod ν) (fun i w => X i w.1+Y i w.2) where
  meas := fun i => ((h.meas i).comp measurable_fst).add ((k.meas i).comp measurable_snd)
  mem := fun i =>
    ((h.mem i).comp_measurePreserving measurePreserving_fst).add
      ((k.mem i).comp_measurePreserving measurePreserving_snd)
  zero := fun i => by
    have a := (h.mem i).integrable (by norm_num)
    have b := (k.mem i).integrable (by norm_num)
    rw [integral_add (a.comp_fst ν) (b.comp_snd μ),
      (sample_integral measurePreserving_fst a).2,(sample_integral measurePreserving_snd b).2,
      h.zero,k.zero,zero_add]
  gaussian := fun c => by
    have a : Measurable (fun w => ∑ i, c i*X i w) :=
      Finset.measurable_fun_sum _ fun i _ => measurable_const.mul (h.meas i)
    have b : Measurable (fun w => ∑ i, c i*Y i w) :=
      Finset.measurable_fun_sum _ fun i _ => measurable_const.mul (k.meas i)
    simp_rw [mul_add,Finset.sum_add_distrib]
    exact iIndepFun.hasGaussianLaw_fun_add
      (gaussian_pull a (h.gaussian c) measurePreserving_fst)
      (gaussian_pull b (k.gaussian c) measurePreserving_snd) (indepFun_prod a b)

theorem independent_pair (h : NormalBlock μ X) (k : NormalBlock ν Y) (i j : ι) :
    (∫ w, (X i w.1+Y i w.2)*(X j w.1+Y j w.2) ∂μ.prod ν)=
      (∫ w, X i w*X j w ∂μ)+(∫ w, Y i w*Y j w ∂ν) := by
  have a : Integrable (fun w => X i w*X j w) μ := (h.mem i).integrable_mul (h.mem j)
  have b : Integrable (fun w => Y i w*Y j w) ν := (k.mem i).integrable_mul (k.mem j)
  have d := ((h.mem i).integrable (by norm_num)).mul_prod ((k.mem j).integrable (by norm_num))
  have e := ((h.mem j).integrable (by norm_num)).mul_prod ((k.mem i).integrable (by norm_num))
  have r (u v x y : ℝ) : (u+v)*(x+y)=(u*x+v*y)+(u*y+x*v) := by ring
  simp_rw [r (X i _) (Y i _) (X j _) (Y j _)]
  have u : Integrable (fun w => X i w.1*X j w.1+Y i w.2*Y j w.2) (μ.prod ν) :=
    (a.comp_fst ν).add (b.comp_snd μ)
  have v : Integrable (fun w => X i w.1*Y j w.2+X j w.1*Y i w.2) (μ.prod ν) := d.add e
  rw [integral_add u v,
    integral_add (a.comp_fst ν) (b.comp_snd μ),integral_add d e,
    (sample_integral measurePreserving_fst a).2,(sample_integral measurePreserving_snd b).2,
    integral_prod_mul,integral_prod_mul,h.zero,h.zero]
  ring

end NormalBlock


end
end SlabHeat3D
