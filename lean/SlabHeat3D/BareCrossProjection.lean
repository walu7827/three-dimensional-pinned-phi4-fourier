import SlabHeat3D.BareFourthForce
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate Matrix
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open Fin.CommRing
open Matrix
variable {n M : ℕ} [NeZero M] {ν : ℝ}
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "Sq" => Matrix J J ℂ
local notation "Ph" => Phase n M

local notation "Root" => Matrix I I ℝ
local notation "Rows" => I → J → ℝ
local notation "Basis" => J → J → ℝ

def bareCrossRead (V : Root) (A : Sq) (p : Rows) (q : Basis) (r : Rows) : Ph → ℂ :=
  ∑ i,∑ b,A (.inr i) b • ∑ l, (
    ((3*p i (.inr l):ℝ):ℂ) • (fun x => ((fourthCube V (r l) x*fourthTriple V (p i) (q b) x:ℝ):ℂ))+
    (q b (.inr l):ℂ) • (fun x => ((fourthCube V (r l) x*fourthTriple V (p i) (p i) x:ℝ):ℂ)))

def bareCrossMatrix (A : Sq) (p : Rows) (q : Basis) (r : Rows) : J → J → ℂ :=
  ∑ i,∑ b,A (.inr i) b • ∑ l, (
    ((3*p i (.inr l):ℝ):ℂ) • fourthCrossMatrix (p i) (q b) (r l)+
    (q b (.inr l):ℂ) • fourthCrossMatrix (p i) (p i) (r l))

theorem bare_cross_projection {ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
    (A : Sq) (p : Rows) (q : Basis) (r : Rows) :
    let V := hartreeEnergyRoot n M hν zero_le_one he hs
    IsHarmonicTwo V (bareCrossRead V A p q r) (fourthWick V (bareCrossMatrix A p q r)) := by
  exact fourth_projection_sum fun i => fourth_projection_sum fun b =>
    fourth_projection_scale _ (fourth_projection_sum fun l =>
      fourth_projection_add
        (fourth_projection_scale _ (fourth_cross_projection hν he hs (p i) (q b) (r l)))
        (fourth_projection_scale _ (fourth_cross_projection hν he hs (p i) (p i) (r l))))

/-- Sum the distinguished input row before matching displacements.
All three terms of the frozen symbol use this same matrix. -/
theorem bare_cross_products (A : Sq) (p : Rows) (q : Basis) (r : Rows) :
    bareCrossMatrix A p q r=returnProducts (fun i j => (p i j:ℂ)) (fun l j => (r l j:ℂ))
      (fun i v => ∑ b,(q b v:ℂ)*A (.inr i) b) := by
  have e (a b : J) : bareCrossMatrix A p q r a b=
      ∑ i,∑ l,fourthBlock (p i) (r l) (fun v => ∑ j,(q j v:ℂ)*A (.inr i) j) l a b := by
    simp only [bareCrossMatrix,Finset.sum_apply,Pi.smul_apply,Pi.add_apply,smul_eq_mul,mul_sum]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
    exact sum_congr rfl fun l _ => fourth_block_sum _ _ q (A (.inr i)) l a b
  funext a b
  rw [e]
  simp only [returnProducts,returnSymmetric,returnSandwich,cPair,mul_add,mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro l _
  simp only [fourthBlock,returnLink,returnMomentum,dotProduct,Complex.ofReal_sum,Complex.ofReal_mul]
  ring

end
end SlabHeat3D
