import SlabHeat3D.GradeValue
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open ProbabilityTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory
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

local notation "Y" => gradeValue hν hg he

/-- Euclidean coefficient columns of the true Gram matrix minus identity.
The physical volume cancels and the ordered-slot factorial is divided out. -/
def gramDefect (U : Matrix I I ℝ) (d : ℕ) (b : SlotArray J (d+1)) (t : Fin (d+1) → J) :=
  ⟪Y U d (pointSlot t),Y U d b⟫_ℝ/((d+1).factorial:ℝ)-b t

local notation "F" => gramDefect hν hg he

theorem gram_column_pair (U : Matrix I I ℝ) (a b : SlotArray J (d+1)) :
    slotPair a (F U d b)=⟪Y U d a,Y U d b⟫_ℝ/((d+1).factorial:ℝ)-slotPair a b := by
  conv_rhs => rw [grade_value_expansion hν hg he U a,sum_inner]
  simp only [slotPair,gramDefect,real_inner_smul_left,mul_sub,Finset.sum_sub_distrib,
    ←mul_div_assoc,Finset.sum_div]

theorem gram_column_metric (U : Matrix I I ℝ) (a b : SlotArray J (d+2)) :
    slotMetric V a (F U (d+1) b)=slotGramError hν hg he U a b := by
  rw [slotMetric,gram_column_pair,slotGramError,slotMetric]
  change ((d+2).factorial:ℝ)*(⟪(O U a).val,(O U b).val⟫_ℝ/((d+2).factorial:ℝ)-slotPair a b)/V=_
  have p : ((d+2).factorial:ℝ)≠0 := by positivity
  rw [mul_sub,mul_div_cancel₀ _ p,sub_div]

theorem gram_column_symmetric (U : Matrix I I ℝ) {b : SlotArray J (d+1)}
    (hb : SlotSymmetric b) : SlotSymmetric (F U d b) := by
  intro p t
  rw [gramDefect,gramDefect,grade_value_point_perm,hb p]

theorem gram_column_exchange (U : Matrix I I ℝ) (a b : SlotArray J (d+1)) :
    slotPair a (F U d b)=slotPair b (F U d a) := by
  rw [gram_column_pair,gram_column_pair,real_inner_comm,slot_pair_comm a b]

theorem gram_column_zero (U : Matrix I I ℝ) (d : ℕ) : F U d 0=0 := by
  funext t
  simp [gramDefect,grade_value_zero]


end
end SlabHeat3D
