import SlabHeat3D.Cut148Select
import SlabHeat3D.Cut148Layout
import SlabHeat3D.Parts152Source
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Root" => Matrix S S ℝ
local notation "Mat" => Matrix J J ℂ

local notation "Ph" => Phase n M

def eval148 (V : Root) (μ : Measure Ph) (x : Ph) (X : Mat) :=
  ∑ c,∑ d,two148 V μ x c d*X c d

def energyPoint148 (V : Root) (μ : Measure Ph) (A : Mat) (t : ℝ)
    (v w y z : Fin 4) : Mat :=
  Matrix.of fun c d => ∑ i,ordered150 V μ A t i v w*
    (fourLabelRows V A t i y c*fourLabelRows V A t i z d)

theorem atom148_sum (V : Root) (μ : Measure Ph) (x : Ph) (A : Mat) (t : ℝ)
    (i l : S) (v : Fin 4) (j : Fin 3) :
    let F := fourLabelRows V A t i
    (∑ u,weight148 V μ x j u*atom148 V A t i l v u)=
      (F v (.inr l)*∑ b,F (pairedTail v j) b*(energyBlock149 V μ l b:ℂ))*
      ∑ c,∑ d,two148 V μ x c d*
        (F (pairedTail v (pairedTail j 0)) c*F (pairedTail v (pairedTail j 1)) d) := by
  intro F
  rw [←(layout148 J j).sum_comp,Fintype.sum_prod_type,sum_comm]
  simp only [Fintype.sum_prod_type,weight148_layout,atom148_layout,
    energyBlock149,Complex.ofReal_sum,Complex.ofReal_mul]
  conv_rhs =>
    lhs
    simp only [mul_sum]
  conv_rhs => simp only [sum_mul]
  conv_rhs => simp only [mul_sum]
  refine sum_congr rfl fun _ _ => ?_
  conv_rhs =>
    rw [sum_comm]
    arg 2
    ext c
    rw [sum_comm]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  dsimp [F]
  ring

abbrev choice148 {α : Type*} (j : Fin 4 × Fin 3) (f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → α) :=
  f j.1 (pairedTail j.1 j.2) (pairedTail j.1 (pairedTail j.2 0)) (pairedTail j.1 (pairedTail j.2 1))

theorem order148_sum (V : Root) (μ : Measure Ph) [IsProbabilityMeasure μ]
    (x : Ph) (A : Mat) (t : ℝ) :
    (∑ u,probe148 V μ (connected148 V μ 1) 2 x u*labelledSixth V A t u)=
      ∑ j : Fin 4 × Fin 3,eval148 V μ x (choice148 j (energyPoint148 V μ A t)) := by
  have e (u) : labelledSixth V A t u=∑ i,∑ l,∑ v,atom148 V A t i l v u := by
    simp only [labelledSixth,Finset.sum_apply]
    rfl
  simp only [e,probe148_one]
  conv_rhs => rw [Fintype.sum_prod_type]
  conv_lhs =>
    simp only [mul_sum]
    simp only [sum_mul]
    rw [sum_comm]
    arg 2
    ext i
    rw [sum_comm]
    arg 2
    ext l
    rw [sum_comm]
    arg 2
    ext v
    rw [sum_comm]
    simp only [atom148_sum]
  conv_lhs =>
    arg 2
    ext i
    rw [sum_comm]
    arg 2
    ext v
    rw [sum_comm]
    simp only [←sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  simp only [eval148,choice148,energyPoint148,Matrix.of_apply,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun c _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun d _ => sum_congr rfl fun i _ => ?_
  simp only [ordered150,←mul_sum]
  ring

end
end SlabHeat3D.EulerSum
