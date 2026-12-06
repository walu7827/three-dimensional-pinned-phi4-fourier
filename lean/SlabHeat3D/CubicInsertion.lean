import SlabHeat3D.GradeVectors
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open ProbabilityTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory
open Function
variable {n M : ℕ} [NeZero M] {ν g ε : ℝ}
local notation "Ph" => Phase n M
local notation "Pol" => ParityPolynomial (Phase n M)
local notation "L" => generator ν g ε 0
variable (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
variable (hn : 0<n)

variable {ι : Type*} [DecidableEq ι]

omit [DecidableEq ι] in
theorem leg_product_degree (s : Finset ι) (l : ι → Ph →L[ℝ] ℝ) :
    Pol s.card (fun x => ∏ i ∈ s, l i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (ParityPolynomial.const (E:=Ph) 1)
  | @insert i s hi ih =>
    simp only [card_insert_of_notMem hi,prod_insert hi]
    exact ih.factor (l i)

/-- Unsigned sum over all labelled slots, including repeated linear forms. -/
def cubicInsertion (s : Finset ι) (l : ι → Ph →L[ℝ] ℝ) (x : Ph) : ℝ :=
  ∑ i ∈ s, ∑ u : Site n M, (x.1 u)^3*l i (momentumDirection u)*(∏ j ∈ s.erase i, l j x)

theorem cubic_insertion_formula (s : Finset ι) (l : ι → Ph →L[ℝ] ℝ) :
    quarticAscent (fun x => ∏ i ∈ s, l i x)=cubicInsertion s l := by
  funext x
  unfold quarticAscent cubicInsertion
  rw [Finset.sum_comm (s:=s)]
  refine sum_congr rfl (fun u _ => ?_)
  have d := fderiv_finset_prod (𝕜:=ℝ) (u:=s) (x:=x) (g:=fun i => ⇑(l i))
    (fun i _ => (l i).differentiableAt)
  unfold momentumD
  rw [d,ContinuousLinearMap.sum_apply,Finset.mul_sum]
  refine sum_congr rfl (fun i _ => ?_)
  rw [(l i).fderiv,ContinuousLinearMap.smul_apply,smul_eq_mul]
  ring

theorem cubic_insertion_degree (s : Finset ι) (l : ι → Ph →L[ℝ] ℝ) :
    Pol (s.card+2) (cubicInsertion s l) := by
  rw [←cubic_insertion_formula]
  exact physical_quartic_ascent_degree (leg_product_degree s l)

end
end SlabHeat3D
