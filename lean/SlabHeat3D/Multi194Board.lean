import SlabHeat3D.Multi194Cut
import SlabHeat3D.Multi194Labels
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Filter
open scoped Matrix Topology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)

variable {k l : ℕ}
local notation "X" => ComplexSlots J l
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s

local notation "C" => forwardCost ν 1
open Fin.CommRing

/-- Change the physical input and output indices back to energy
coordinates. The input chart is symmetric. No factorial is divided
out at this stage of the Appell calculation. -/
def multi194 (k : ℕ) (second : Bool) (K : X) : ComplexSlots J k :=
  chartAction194 U (∑ q ∈ others194 k l,act194 (matrix194 p a s q second) (chartAction194 U K))

def cost194 (ν : ℝ) (k l : ℕ) :=
  forwardCost ν 1^k*budget194 ν k l

include p in
theorem cost_pos194 : 0≤cost194 ν k l :=
  mul_nonneg (pow_nonneg (zero_le_one.trans (forward_cost_one zero_le_one)) _) (total_pos194 p)

/-- First cut at a fixed physical separation, then use the readings.
All factors outside the two input norms are independent of the board. -/
theorem board194 (k : ℕ) (second : Bool) (r : ℕ) (K : X) {b : ℝ} (bp : 0≤b)
    (read : Reads194 U K (l-2) b) :
    layerSize (multi194 p a s k second K)≤
      power194 second ε*(cost194 ν k l*
        (Real.sqrt (count194 r)*(C^(l-2)*b)+Real.exp (-rate194 ν (k+l)*r)*(C^l*layerSize K))) := by
  classical
  have cp := zero_le_one.trans (forward_cost_one (ν:=ν) (show (0:ℝ)≤1 from zero_le_one))
  let Z := chartAction194 U K
  let F := fun q : Finpartition (univ : Finset (Fin k ⊕ Fin l)) => act194 (matrix194 p a s q second) Z
  let D := Real.sqrt (count194 r)*(C^(l-2)*b)
  let E := Real.exp (-rate194 ν (k+l)*r)
  have each (q) (hq : q ∈ others194 k l) :
      layerSize (F q)≤tailBudget194 ν q*(power194 second ε*(D+E*(C^l*layerSize K))) := by
    unfold others194 at hq
    obtain ⟨B,hb,e,marks⟩ := layout194 (mem_filter.mp hq).2
    have t := cut194 p a s (mem_filter.mp hq).1 hb second e marks r Z
    dsimp only at t
    rw [card_univ,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin] at t
    have w := mul_nonneg (power_pos194 a second) (budget_pos194 p q)
    refine t.trans ((add_le_add (mul_le_mul_of_nonneg_left (near_size194 p a s e r K bp read) w)
      (mul_le_mul_of_nonneg_left (chart_size194 p a s K)
        (mul_nonneg w (Real.exp_pos _).le))).trans_eq ?_)
    unfold D E
    ring
  refine (chart_size194 p a s (∑ q ∈ others194 k l,F q)).trans
    ((mul_le_mul_of_nonneg_left ((size_sum194 (others194 k l) F).trans (sum_le_sum each))
      (pow_nonneg cp _)).trans_eq ?_)
  rw [←sum_mul]
  unfold cost194 budget194 D E
  ring

end
end SlabHeat3D.EulerSum
