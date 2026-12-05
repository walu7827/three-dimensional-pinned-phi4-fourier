import SlabHeat3D.QuarticWindowError
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
open Matrix
open scoped Matrix MatrixOrder
variable {n : ℕ}
local notation "N" => Fin (n+1)
variable {M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "I" => Site n M
local notation "oneSpring" => (by norm_num : (0:ℝ)≤1)
local notation "Mat" => Matrix J J ℂ
local notation "RM" => Matrix J J ℝ
local notation "Root" => Matrix I I ℝ
local notation "V" => slabVolume n M
/-- Expand the two brackets of R1 (4) that cross all four legs. The
right input column carries Θ. The factor 1/V is included once. -/
def recordCoefficient (C : Mat) (z : (I × I) × (J × J)) : ℂ :=
  let i := Sum.inl z.1.1
  let j := Sum.inl z.1.2
  let a := z.2.1
  let b := z.2.2
  (6*C i j^3*C a b+18*C i j^2*C i b*C a j)*(momentumSign b:ℂ)/(V:ℂ)

def mixedRecord (C P R : Mat) :=
  ∑ z,recordCoefficient C z*(P (.inr z.1.1) z.2.1*R (.inr z.1.2) z.2.2)

/-- Unnormalized site sum in the first two terms of R1 (4). P and R
are allowed different times until the common frequency is integrated. -/
def quarticSiteSum (C P R : Mat) :=
  ∑ z : I × I,
    (6*C (.inl z.1) (.inl z.2)^3*(P*C*(reverseColumns R)ᵀ) (.inr z.1) (.inr z.2)+
    18*C (.inl z.1) (.inl z.2)^2*(C*(reverseColumns R)ᵀ) (.inl z.1) (.inr z.2)*
      (P*C) (.inr z.1) (.inl z.2))

theorem mixed_record_sum (C P R : Mat) :
    mixedRecord C P R=quarticSiteSum C P R/(V:ℂ) := by
  rw [mixedRecord,Fintype.sum_prod_type,quarticSiteSum,Finset.sum_div]
  apply sum_congr rfl
  intro z _
  rw [Fintype.sum_prod_type]
  simp only [Matrix.mul_apply,transpose_apply,reverseColumns,recordCoefficient,Finset.sum_mul]
  rw [sum_comm (f:=fun b a => P (.inr z.1) a*C a b*(R (.inr z.2) b*(momentumSign b:ℂ)))]
  simp only [Finset.mul_sum,Finset.sum_mul,←sum_add_distrib,Finset.sum_div]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

theorem mixed_record_diagonal (C P : Mat) :
    mixedRecord C P P=signedContraction C P := by
  rw [mixed_record_sum,signed_contraction_formula]
  simp [quarticSiteSum,recordBracket,pairSlice,energyIndex]

end
end SlabHeat3D
