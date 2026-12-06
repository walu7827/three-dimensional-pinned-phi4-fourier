import SlabHeat3D.DegreeGram
import SlabHeat3D.SlotFactorial
namespace SlabHeat3D
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false

open scoped Matrix
variable {n M : ℕ} [NeZero M] {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
    (hs : 3*ε<ν^4) {h : ℝ} (hh : h ∈ Set.Icc (0:ℝ) 1)
local notation "J" => SlabCoord (Site n M)
local notation "v" => hartreeProfile n M hν hg he hs
local notation "μ" => staticLaw ν g ε v h
local notation "I" => Site n M
local notation "U" => hartreeEnergyRoot n M hν hg he hs
local notation "H" => physicalHartree n M hν hg he hs
variable {k l L : ℕ}
local notation "ρ" => referenceGibbs U
local notation "γ" => gibbs n M ν g ε
local notation "T" => DegreeIndex J L
local notation "R" => Real.exp (chartExponent ν g (variationExponent ν g)*((L:ℝ)+1)^2)

/-- Coordinates in which the sum of the paper's factorial metrics
is the ordinary Euclidean metric divided by the slab volume. -/
def degreeCoordinates {X : Type*} (K : ∀ i : Fin (L+1),SlotArray X i.val)
    (a : DegreeIndex X L) := Real.sqrt (a.1.val.factorial:ℝ)*K a.1 a.2

theorem degree_coordinates_metric {X : Type*} [Fintype X] (V : ℝ)
    (K P : ∀ i : Fin (L+1),SlotArray X i.val) :
    (∑ a,degreeCoordinates K a*degreeCoordinates P a)/V=
      ∑ i,slotMetric V (K i) (P i) := by
  rw [Fintype.sum_sigma,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  unfold slotMetric slotPair
  rw [Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  simp only [degreeCoordinates]
  have e := Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) i.val.factorial)
  rw [mul_mul_mul_comm,←sq,e]

def normalizedAppell (B : Matrix I I ℝ) (m : Measure (Phase n M)) (a : T) (x : Phase n M) :=
  energyAppell B m a.2 x/Real.sqrt (a.1.val.factorial:ℝ)

def degreeEvaluation (B : Matrix I I ℝ) (m : Measure (Phase n M)) (y : T → ℝ) (x : Phase n M) :=
  ∑ a,y a*normalizedAppell B m a x

theorem degree_evaluation_slots (B : Matrix I I ℝ) (m : Measure (Phase n M))
    (K : ∀ i : Fin (L+1),SlotArray J i.val) (x : Phase n M) :
    degreeEvaluation B m (degreeCoordinates K) x=∑ i,∑ a,K i a*energyAppell B m a x := by
  rw [degreeEvaluation,Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro a _
  have p : 0<Real.sqrt (i.val.factorial:ℝ) := by positivity
  simp only [degreeCoordinates,normalizedAppell]
  field_simp

include hh

theorem normalized_appell_integral (a d : T) :
    Integrable (fun x => normalizedAppell U μ a x*normalizedAppell U μ d x) μ ∧
    (∫ x,normalizedAppell U μ a x*normalizedAppell U μ d x ∂μ)=degreeGram U μ a d := by
  have e := energy_gram_change hν hg he hs hh U a.2 d.2
  simp only [normalizedAppell,div_mul_div_comm]
  exact ⟨e.1.div_const _,integral_div _ _⟩

theorem degree_gram_integral (y z : T → ℝ) :
    Integrable (fun x => degreeEvaluation U μ y x*degreeEvaluation U μ z x) μ ∧
    (∫ x,degreeEvaluation U μ y x*degreeEvaluation U μ z x ∂μ)=
      ∑ a,∑ d,y a*z d*degreeGram U μ a d := by
  have b := gram_integral_change μ (normalizedAppell U μ) (normalizedAppell U μ)
    (fun a d : T => (normalized_appell_integral hν hg he hs hh a d).1) y z
  simp_rw [fun a d : T => (normalized_appell_integral hν hg he hs hh a d).2] at b
  exact b

end
end SlabHeat3D
