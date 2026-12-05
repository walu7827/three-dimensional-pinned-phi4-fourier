import SlabHeat3D.StaticRankBounds
import SlabHeat3D.PositionSquare
import SlabHeat3D.PolarPhysicalBalance
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate Matrix
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000

open Fin.CommRing Matrix ProbabilityTheory
variable {n M : ℕ} [NeZero M]
variable {ν : ℝ}
local notation "I" => Site n M

local notation "J" => SlabCoord (Site n M)
local notation "Ph" => Phase n M
local notation "TG" => Function.HasTemperateGrowth
variable {e : ℝ} (p : 0<ν) (he : 0≤e) (s : 3*e<ν^4)
local notation "G" => gibbs n M ν 1 e

def forceAxis : J → Ph :=
  Sum.elim (fun i => (Pi.single i 1,0)) momentumDirection

def forceVarianceCost (ν : ℝ) := 1+1/ν^2

include p he s

/-- R8 §2. Integrate the R7 gradient estimate in the actual Gibbs law.
The Green kernel has constant row sum on the open slab too. -/
theorem true_force_variance {f : Ph → ℝ} (h : TG f) :
    (∫ x,f x^2 ∂G)-(∫ x,f x ∂G)^2≤
      forceVarianceCost ν*∑ j : J,∫ x,(fderiv ℝ f x (forceAxis j))^2 ∂G := by
  have g := hartree_gradient_covariance (n:=n) (M:=M) p zero_le_one he s
    (show (1:ℝ) ∈ Set.Icc 0 1 by simp)
  rw [static_law_actual] at g
  let H := (hartreeMatrix ν 1 0 (0 : Field n M))⁻¹
  let u := positionSize G f
  let v := momentumSize G f
  have a := symmetric_envelope_bound u H H
    (fun i j => (abs_of_nonneg (bare_green_positive p zero_le_one i j)).le)
    (bare_green_swap p zero_le_one) _ (bare_green_mass p zero_le_one)
  have b := (le_abs_self _).trans (g f f h h)
  have m : (∑ i,∑ j,H i j*u i*u j)≤1/ν^2*∑ i,u i^2 := by
    refine le_trans (le_of_eq ?_) a
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have q (i : I) : u i^2=∫ x,(positionD i f x)^2 ∂G := Real.sq_sqrt (by positivity)
  have z (i : I) : v i^2=∫ x,(momentumD i f x)^2 ∂G := Real.sq_sqrt (by positivity)
  simp only [sum_add_distrib,ite_mul,zero_mul,one_mul,sum_ite_eq,Finset.mem_univ,if_true] at b
  rw [Fintype.sum_sum_type]
  change _≤forceVarianceCost ν*((∑ i,∫ x,(positionD i f x)^2 ∂G)+∑ i,∫ x,(momentumD i f x)^2 ∂G)
  simp_rw [←q,←z]
  simp only [sq]
  refine b.trans ?_
  change (∑ i,∑ j,H i j*u i*u j)+(∑ i,v i*v i)≤_
  refine (add_le_add m (le_refl _)).trans ?_
  simp only [←sq,forceVarianceCost]
  have n₁ : 0≤∑ i,u i^2 := by positivity
  have n₂ : 0≤1/ν^2*∑ i,v i^2 := by positivity
  linarith

end
end SlabHeat3D
