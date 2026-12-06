import SlabHeat3D.DrivenGaussian
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open ProbabilityTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory

variable {Ω Ω' ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [Fintype ι]
    {μ : Measure Ω} {ν : Measure Ω'}

structure NormalBlock (μ : Measure Ω) (X : ι → Ω → ℝ) : Prop where
  meas : ∀ i, Measurable (X i)
  mem : ∀ i, MemLp (X i) 2 μ
  zero : ∀ i, (∫ w, X i w ∂μ)=0
  gaussian : ∀ c : ι → ℝ, HasGaussianLaw (fun w => ∑ i, c i*X i w) μ

theorem linear_pair {X Y : ι → Ω → ℝ} (hx : ∀ i, MemLp (X i) 2 μ)
    (hy : ∀ i, MemLp (Y i) 2 μ) (c d : ι → ℝ) :
    (∫ w, (∑ i, c i*X i w)*(∑ j, d j*Y j w) ∂μ)=
      ∑ i, ∑ j, (c i*d j)*(∫ w, X i w*Y j w ∂μ) := by
  have k (i j : ι) : Integrable (fun w => c i*X i w*(d j*Y j w)) μ :=
    ((hx i).const_mul _).integrable_mul ((hy j).const_mul _)
  simp_rw [Finset.sum_mul,Finset.mul_sum]
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => k i j))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finset_sum _ (fun j _ => k i j)]
  exact Finset.sum_congr rfl fun j _ => by
    simp_rw [mul_mul_mul_comm (c i) _ (d j),integral_const_mul]

namespace NormalBlock
variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {X : ι → Ω → ℝ} {Y : ι → Ω' → ℝ}

theorem linear_zero (h : NormalBlock μ X) (c : ι → ℝ) :
    (∫ w, ∑ i, c i*X i w ∂μ)=0 := by
  rw [integral_finset_sum _ (fun i _ => ((h.mem i).integrable (by norm_num)).const_mul _)]
  simp_rw [integral_const_mul,h.zero,mul_zero,Finset.sum_const_zero]

theorem projection_map (h : NormalBlock μ X) (k : NormalBlock ν Y)
    (p : ∀ i j, (∫ w, X i w*X j w ∂μ)=∫ w, Y i w*Y j w ∂ν) (c : ι → ℝ) :
    μ.map (fun w => ∑ i, c i*X i w)=ν.map (fun w => ∑ i, c i*Y i w) := by
  rw [(h.gaussian c).map_eq_gaussianReal,(k.gaussian c).map_eq_gaussianReal,
    variance_of_integral_eq_zero (h.gaussian c).aemeasurable (h.linear_zero c),
    variance_of_integral_eq_zero (k.gaussian c).aemeasurable (k.linear_zero c),
    h.linear_zero,k.linear_zero]
  simp_rw [sq,linear_pair h.mem h.mem,linear_pair k.mem k.mem,p]

theorem map_eq (h : NormalBlock μ X) (k : NormalBlock ν Y)
    (p : ∀ i j, (∫ w, X i w*X j w ∂μ)=∫ w, Y i w*Y j w ∂ν) :
    μ.map (fun w i => X i w)=ν.map (fun w i => Y i w) := by
  classical
  apply Measure.ext_of_charFunDual
  funext L
  let c := fun i => L (Pi.single i 1)
  have e (v : ι → ℝ) : L v=∑ i, c i*v i := by
    have a (i : ι) : Pi.single i (v i)=v i • (Pi.single i 1 : ι → ℝ) := by
      ext j
      by_cases b : j=i <;> simp [Pi.single_apply,b]
    conv_lhs => rw [←Finset.univ_sum_single v]
    simp_rw [map_sum,a,map_smul,smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have d : (μ.map (fun w i => X i w)).map L=(ν.map (fun w i => Y i w)).map L := by
    rw [Measure.map_map L.continuous.measurable (measurable_pi_lambda _ h.meas),
      Measure.map_map L.continuous.measurable (measurable_pi_lambda _ k.meas)]
    simp only [Function.comp_def,e]
    exact h.projection_map k p c
  let f := fun r : ℝ => Complex.exp ((r:ℂ)*Complex.I)
  have cf : Continuous f := by unfold f; fun_prop
  have a (ρ : Measure (ι → ℝ)) : charFunDual ρ L=∫ r, f r ∂ρ.map L :=
    (charFunDual_apply L).trans
      (integral_map L.continuous.measurable.aemeasurable cf.aestronglyMeasurable).symm
  rw [a,a,d]

end NormalBlock


end
end SlabHeat3D
