import SlabHeat3D.ClosedLimit
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
local notation "Fn" => PacketPoint → ℂ

local notation "B" => Bool → Bool → PacketPoint → ℂ
local notation "J" => Fin 4

def chosenLine (R : B) (i j t : J) := R (decide (t=i)) (decide (t=j))

def pairedFour (R : B) (X : ℝ) (i j : J) :=
  let a := chosenLine R i j
  localFour (a 0) (a 1) (a 2) (a 3) X

private theorem pair_class (R : B) (X : ℝ) (i j : J) :
    pairedFour R X i j=
      let Q := R false false
      if i=j then localFour Q Q Q (R true true) X
      else localFour Q Q (R false true) (R true false) X := by
  fin_cases i <;> fin_cases j <;>
    simp +decide [pairedFour,chosenLine,localFour] <;>
    apply tsum_congr <;> intro h <;> ring

/-- The four equal-position choices and twelve distinct-position
choices reproduce the two Wick terms with the common factor 4!/4². -/
theorem pair_average (C F : PacketPoint → Matrix Bool Bool ℂ) (X : ℝ) :
    localContraction C F X=(24/4^2:ℂ)*∑ i,∑ j,pairedFour (localBracket C F) X i j := by
  simp_rw [pair_class]
  simp +decide [Fin.sum_univ_four,localContraction]
  ring

def pairedProduct (R : B) (X : ℝ) (i j : J) (k : FreeWaves) :=
  ∏ t,chosenLine R i j t (X,closedWaves k t)

theorem paired_integral {R : B} {X K : ℝ} (k : 0≤K)
    (a : ∀ i j,∃ f : ℕ → Fn,RowApprox X K f (R i j)) (i j : J) :
    Integrable (pairedProduct R X i j) freeLaw ∧
    pairedFour R X i j=∫ z,pairedProduct R X i j z ∂freeLaw := by
  have e (t : J) : ∃ f : ℕ → Fn,RowApprox X K f (chosenLine R i j t) := a _ _
  choose f h using e
  have t : pairedProduct R X i j=closedProduct (chosenLine R i j 0)
      (chosenLine R i j 1) (chosenLine R i j 2) (chosenLine R i j 3) X := by
    funext z
    rw [pairedProduct,Fin.prod_univ_four]
    rfl
  rw [t]
  exact closed_limit k (h 0) (h 1) (h 2) (h 3)

theorem pair_average_integral {C F : PacketPoint → Matrix Bool Bool ℂ} {X K : ℝ}
    (k : 0≤K) (a : ∀ i j,∃ f : ℕ → Fn,RowApprox X K f (localBracket C F i j)) :
    localContraction C F X=∫ z,(24/4^2:ℂ)*
      ∑ i,∑ j,pairedProduct (localBracket C F) X i j z ∂freeLaw := by
  have p := paired_integral k a
  rw [pair_average,integral_const_mul,integral_finset_sum _ (fun i _ =>
    integrable_finset_sum _ (fun j _ => (p i j).1))]
  simp_rw [fun i => integral_finset_sum univ (fun j _ => (p i j).1),fun i j => (p i j).2]

end
end SlabHeat3D
