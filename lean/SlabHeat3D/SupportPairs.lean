import SlabHeat3D.SubsetGradients
import SlabHeat3D.BareGreen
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
local notation "TG" => Function.HasTemperateGrowth

/-- RHS of the R7 auxiliary gradient flow estimate. The two terms
correspond to position diffusion and independent momentum relaxation. -/
def positionSize (ρ : Measure Ph) (f : Ph → ℝ) (i : I) :=
  Real.sqrt (∫ x,(positionD i f x)^2 ∂ρ)

def momentumSize (ρ : Measure Ph) (f : Ph → ℝ) (i : I) :=
  Real.sqrt (∫ x,(momentumD i f x)^2 ∂ρ)

/-- Still an input. This is the inequality to be proved by integrating
the gradient semigroup comparison in R7 §2. -/
def GradientCovarianceBound (ν g : ℝ) (ρ : Measure Ph) : Prop :=
  ∀ f b : Ph → ℝ,TG f → TG b →
    |(∫ x,f x*b x ∂ρ)-(∫ x,f x ∂ρ)*(∫ x,b x ∂ρ)|≤
      ∑ i,∑ j,((hartreeMatrix ν g 0 (0 : Field n M))⁻¹ i j*
        positionSize ρ f i*positionSize ρ b j+
        (if i=j then (1:ℝ) else 0)*momentumSize ρ f i*momentumSize ρ b j)

variable {α β : Type*} [DecidableEq β] [Fintype β]

private theorem count_sites (loc : α → β) (s : Finset α) :
    (∑ i : β,((s.filter (fun x => loc x=i)).card:ℝ))=s.card := by
  exact_mod_cast (Finset.card_eq_sum_card_fiberwise (s:=s) (t:=Finset.univ)
    (f:=loc) (fun _ _ => Finset.mem_univ _)).symm

/-- Summing site multiplicities charges at most one pair for each pair
of occurrences. No factor of the number of sites enters. -/
theorem support_pair_sum (loc : α → β) (u v : Finset α) (K : β → β → ℝ)
    {C A B : ℝ} (ha : 0≤A) (hb : 0≤B)
    (hk : ∀ x ∈ u,∀ y ∈ v,K (loc x) (loc y)≤C) :
    (∑ i,∑ j,K i j*((u.filter (fun x => loc x=i)).card*A)*
      ((v.filter (fun y => loc y=j)).card*B))≤
      C*(u.card:ℝ)*(v.card:ℝ)*A*B := by
  let a := fun i => ((u.filter (fun x => loc x=i)).card:ℝ)*A
  let b := fun j => ((v.filter (fun y => loc y=j)).card:ℝ)*B
  have e (i j) : K i j*a i*b j≤C*a i*b j := by
    rcases (u.filter (fun x => loc x=i)).eq_empty_or_nonempty with h|⟨x,hx⟩
    · simp [a,h]
    rcases (v.filter (fun y => loc y=j)).eq_empty_or_nonempty with h|⟨y,hy⟩
    · simp [b,h]
    obtain ⟨hu,hxi⟩ := Finset.mem_filter.mp hx
    obtain ⟨hv,hyj⟩ := Finset.mem_filter.mp hy
    subst i; subst j
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hk x hu y hv)
      (by unfold a; positivity)) (by unfold b; positivity)
  apply (Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => e i j))).trans
  simp only [←Finset.mul_sum,←Finset.sum_mul,a,b,count_sites]
  exact le_of_eq (by ring)


end
end SlabHeat3D
