import SlabHeat3D.GeneratorPair
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open ProbabilityTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory
open Function
variable {n M : ℕ} [NeZero M] {ι : Type*}

theorem trial_sum_growth (s : Finset ι) (c : ι → ℝ) {a : ι → Phase n M → ℝ}
    (h : ∀ i, HasTemperateGrowth (a i)) :
    HasTemperateGrowth (fun x => ∑ i ∈ s, c i*a i x) := by
  fun_prop

theorem trial_sum_direction (s : Finset ι) (c : ι → ℝ) {a : ι → Phase n M → ℝ}
    (h : ∀ i, HasTemperateGrowth (a i)) (x v : Phase n M) :
    fderiv ℝ (fun y => ∑ i ∈ s, c i*a i y) x v =
      ∑ i ∈ s, c i*fderiv ℝ (a i) x v := by
  have d (i) : DifferentiableAt ℝ (a i) x :=
    (h i).1.differentiable (by simp) x
  rw [fderiv_fun_sum (fun i _ => (d i).const_mul (c i)),ContinuousLinearMap.sum_apply]
  exact sum_congr rfl (fun i _ => by
    change fderiv ℝ (fun y => c i • a i y) x v = _
    rw [fderiv_fun_const_smul (d i)]
    rfl)

theorem trial_sum_generator (ν g ε δ : ℝ) (s : Finset ι) (c : ι → ℝ)
    {a : ι → Phase n M → ℝ} (h : ∀ i, HasTemperateGrowth (a i)) (x : Phase n M) :
    generator ν g ε δ (fun y => ∑ i ∈ s, c i*a i y) x =
      ∑ i ∈ s, c i*generator ν g ε δ (a i) x := by
  have b (u : Face M → Site n M) :
      (∑ j, momentumD (u j) (momentumD (u j) (fun y => ∑ i ∈ s, c i*a i y)) x) =
      ∑ i ∈ s, c i*(∑ j, momentumD (u j) (momentumD (u j) (a i)) x) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm (s:=s)]
    refine sum_congr rfl (fun j _ => ?_)
    have e : momentumD (u j) (fun y => ∑ i ∈ s, c i*a i y) =
        fun y => ∑ i ∈ s, c i*momentumD (u j) (a i) y :=
      funext (fun y => trial_sum_direction s c h y _)
    rw [e]
    exact trial_sum_direction s c (a:=fun i => momentumD (u j) (a i))
      (fun i => phase_direction_temperate (h i) _) x _
  simp_rw [generator_from_slabDrift]
  rw [trial_sum_direction s c h,b left,b right]
  rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  exact sum_congr rfl (fun i _ => by ring)


end
end SlabHeat3D
