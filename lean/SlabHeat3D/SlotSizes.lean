import SlabHeat3D.SlotDescent
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open ProbabilityTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory

variable {X : Type*} [Fintype X] {k : ℕ}

def slotSize (V : ℝ) (a : SlotArray X k) := √(slotMetric V a a)

theorem slot_size_sq {V : ℝ} (hv : 0<V) (a : SlotArray X k) :
    slotSize V a ^ 2=slotMetric V a a := by
  apply Real.sq_sqrt
  rw [slot_metric_self,slotSq]
  positivity

def volumeNorm {E : Type*} [NormedAddCommGroup E] (V : ℝ) (x : E) := ‖x‖/√V

theorem volume_norm_sq {E : Type*} [NormedAddCommGroup E] {V : ℝ} (hv : 0<V) (x : E) :
    volumeNorm V x ^ 2=‖x‖^2/V := by
  rw [volumeNorm,div_pow,Real.sq_sqrt hv.le]

theorem volume_norm_add {E : Type*} [NormedAddCommGroup E] (V : ℝ) (x y : E) :
    volumeNorm V (x+y)≤volumeNorm V x+volumeNorm V y := by
  rw [volumeNorm,volumeNorm,volumeNorm,←add_div]
  exact div_le_div_of_nonneg_right (norm_add_le ..) (Real.sqrt_nonneg _)

open scoped Matrix
variable {n M d : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Ph" => Phase n M
local notation "Pol" => ParityPolynomial (Phase n M)

variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
local notation "G" => gibbs n M ν g ε
local notation "H" => Lp ℝ 2 G
local notation "π₁" => gibbsGradeProjection (n:=n) (M:=M) hν hg he
local notation "Q" => gibbsNextGrade (n:=n) (M:=M) hν hg he
local notation "v" => realTrial hν hg he
local notation "O" => slotObservable hν hg he
local notation "V" => slabVolume n M

/-- A single, real, projected grade in (173). No restriction to a frame. -/
def SlotGramBound (U : Matrix I I ℝ) (d : ℕ) (δ : ℝ) : Prop :=
  ∀ a b : SlotArray J (d+2), SlotSymmetric a → SlotSymmetric b →
    |slotGramError hν hg he U a b|≤δ*slotSize V a*slotSize V b

theorem slot_gram_comparison {U : Matrix I I ℝ} {δ : ℝ}
    (m : SlotGramBound hν hg he U d δ) (small : δ≤1/2)
    {a : SlotArray J (d+2)} (ha : SlotSymmetric a) :
    slotSize V a≤2*volumeNorm V (O U a).val ∧
      volumeNorm V (O U a).val≤2*slotSize V a := by
  have h := abs_le.mp (m a a ha ha)
  rw [slotGramError,real_inner_self_eq_norm_sq,←volume_norm_sq slab_volume_pos,
    ←slot_size_sq slab_volume_pos] at h
  have s : 0≤slotSize V a := Real.sqrt_nonneg _
  have q : 0≤volumeNorm V (O U a).val := by unfold volumeNorm; positivity
  have r := mul_le_mul_of_nonneg_right small (sq_nonneg (slotSize V a))
  constructor
  · apply le_of_sq_le_sq _ (by positivity)
    nlinarith only [r,h.1,sq_nonneg (slotSize V a)]
  · apply le_of_sq_le_sq _ (by positivity)
    nlinarith only [r,h.2,sq_nonneg (slotSize V a)]


end
end SlabHeat3D
