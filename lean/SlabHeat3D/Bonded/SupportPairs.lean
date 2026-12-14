import SlabHeat3D.SupportPairs
import SlabHeat3D.Bonded.Base
import SlabHeat3D.Bonded.Energy
import SlabHeat3D.Bonded.GibbsPositions
import SlabHeat3D.Bonded.GibbsSource
import SlabHeat3D.Bonded.GibbsTemperate
import SlabHeat3D.Bonded.HartreePhysicalDrift
import SlabHeat3D.Bonded.HartreeSlab
import SlabHeat3D.Bonded.LatticePolynomial
import SlabHeat3D.Bonded.Nonexplosion
import SlabHeat3D.Bonded.PotentialWork
import SlabHeat3D.Bonded.Preparation
import SlabHeat3D.Bonded.PreparedMoment
import SlabHeat3D.Bonded.QuarticHessian
import SlabHeat3D.Bonded.Slab
import SlabHeat3D.Bonded.SlabGreenComparison
import SlabHeat3D.Bonded.StaticInterpolation
import SlabHeat3D.Bonded.StaticNormalization
import SlabHeat3D.Bonded.StaticParts
import SlabHeat3D.Bonded.StaticScore
import SlabHeat3D.Bonded.Trajectory
namespace SlabHeat3D.Bonded
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open ProbabilityTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory
open scoped Matrix
variable {n M : ℕ} [NeZero M]
variable [BondWeights n]
local notation "I" => Site n M
local notation "Ph" => Phase n M
local notation "TG" => Function.HasTemperateGrowth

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

end
end SlabHeat3D.Bonded
