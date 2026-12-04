import SlabHeat3D.StaticMomentDerivative
import SlabHeat3D.StaticHarmonic
import SlabHeat3D.MomentDifferentiation
import SlabHeat3D.CumulantClustering
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open ProbabilityTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory
open scoped Matrix
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "Ph" => Phase n M
local notation "Conf" => Field n M
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
local notation "G" => gibbs n M ν g ε
local notation "K" => hartreeMatrix ν g 0 (0 : Field n M)
local notation "J₀" => Set.Icc (0:ℝ) 1
local notation "TG" => Function.HasTemperateGrowth
variable (c : Field n M) (hc : ∀ i,0≤c i) {h : ℝ} (hh : h ∈ J₀)
local notation "w" => staticWeight ν g ε c
local notation "Z" => staticMass ν g ε c
local notation "μ" => staticLaw ν g ε c
variable {α : Type*} [DecidableEq α] {s : Finset α}

/-- Labels distinguish occurrences, including repeated physical coordinates. -/
def labelMoment {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω)
    (F : α → Ω → ℝ) (b : Finset α) : ℝ := ∫ x,∏ i ∈ b,F i x ∂ρ

def jointCumulant {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω)
    (F : α → Ω → ℝ) (b : Finset α) : ℝ := partitionCumulant (labelMoment ρ F) b

theorem label_product_growth {F : α → Ph → ℝ} (hf : ∀ a,TG (F a)) (b : Finset α) :
    TG (fun x => ∏ i ∈ b,F i x) := by
  induction b using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact Function.HasTemperateGrowth.const _
  | @insert a b ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hf a).mul ih

include hν hg he hc hh

/-- R7 (58) on the normalized physical interpolation, including both endpoints. -/
theorem static_cumulant_deriv (hs : s.Nonempty) (F : α → Ph → ℝ) (hf : ∀ a,TG (F a))
    (z : I → α) (fresh : ∀ i,z i ∉ s) (hz : ∀ i,F (z i)=quarticInsertion c i) :
    HasDerivWithinAt (fun t => jointCumulant (μ t) F s)
      (-ε*∑ i,jointCumulant (μ h) F (insert (z i) s)) J₀ h := by
  letI := static_probability hν hg he c hc hh
  apply cumulant_insertion_deriv (fun t => labelMoment (μ t) F) z ε hs fresh (by simp [labelMoment])
  intro b hb
  apply (static_observable_deriv hν hg he c hc hh (label_product_growth hf b)).congr_deriv
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp [labelMoment,Finset.prod_insert (show z i ∉ b from fun a => fresh i (hb a)),hz]

/-- Differentiate the first derivative on the same closed interval.
The two insertions may have identical site indices. -/
theorem static_cumulant_second (F : α → Ph → ℝ) (hf : ∀ a,TG (F a))
    (z y : I → α) (fresh : ∀ j i,y j ∉ insert (z i) s)
    (hy : ∀ j,F (y j)=quarticInsertion c j) :
    HasDerivWithinAt (fun t => -ε*∑ i,jointCumulant (μ t) F (insert (z i) s))
      (ε^2*∑ i,∑ j,jointCumulant (μ h) F (insert (y j) (insert (z i) s))) J₀ h := by
  have a := HasDerivWithinAt.fun_sum (u:=Finset.univ) (fun i _ =>
    static_cumulant_deriv hν hg he c hc hh (Finset.insert_nonempty (z i) s) F hf y
      (fun j => fresh j i) hy)
  apply (a.const_mul (-ε)).congr_deriv
  rw [←Finset.mul_sum]
  ring

/-- R21 §2, step 2 before the lattice summation. Step 1 supplies the
two hypotheses on actual subset products uniformly along the path. -/
theorem static_cumulant_cluster (F : α → Ph → ℝ)
    (d : α → α → ℝ) (zero : ∀ i,d i i=0) (tri : ∀ i j k,d i k≤d i j+d j k)
    {x y : α} (hx : x ∈ s) (hy : y ∈ s) (hne : x≠y) (hd : 0≤d x y)
    {B D a : ℝ} (hB : 0≤B) (hD : 0≤D)
    (hm : ∀ t ⊆ s,|labelMoment (μ h) F t|≤B^t.card)
    (cov : ∀ u ⊆ s,∀ v ⊆ s,Disjoint u v → u.Nonempty → v.Nonempty →
      ∀ L : ℝ,(∀ i ∈ u,∀ j ∈ v,L≤d i j) →
      |labelMoment (μ h) F (u ∪ v)-labelMoment (μ h) F u*labelMoment (μ h) F v|≤
        D*Real.exp (-a*L)*B^(u.card+v.card)) :
    |jointCumulant (μ h) F s|≤(s.card:ℝ)^s.card*s.card.factorial*(s.card:ℝ)*
      (D*Real.exp (-a*(d x y/s.card)))*B^s.card := by
  letI := static_probability hν hg he c hc hh
  exact cumulant_two_group_bound _ (by simp [labelMoment]) d zero tri hx hy hne hd hB hD hm cov


end
end SlabHeat3D
