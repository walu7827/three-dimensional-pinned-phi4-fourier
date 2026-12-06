import SlabHeat3D.Return44Exchange
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter
open scoped Matrix ComplexConjugate Topology Interval
open PacketTopology ProbabilityTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 8192

variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "J" => SlabCoord (Site n M)
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)

local notation "Rows" => S → J → ℂ
local notation "Quad" => J → J → ℂ

def innerPair44 (D : Quad) (Y Z : Rows) (i : S) :=
  ∑ a,∑ b,D a b*Y i a*Z i b

/-- First same-site pair in R14 §4. The two uncontracted rows
multiply the same weighted diagonal, with both exchanged terms. -/
theorem same44_positions (D : Quad) (G P Q Y Z : Rows) (x y : J) :
    sameTrace44 D false (exchangeBlock44 G P Q Y Z) x y=
      ∑ i,(∑ l,D (.inl l) (.inl l)*exchange44 P Q G i l)*Y i x*Z i y := by
  simp only [sameTrace44,exchangeBlock44,block44_entry,mul_sum]
  rw [swap44_sums]
  simp only [sum_mul]
  refine sum_congr rfl fun i _ => sum_congr rfl fun l _ => ?_
  simp [pos44,ite_mul,mul_ite]
  ring

/-- Second same-site pair, still with the actual covariance in t_i.
Only the diagonal l=l' of the position block survives. -/
theorem same44_remaining (D : Quad) (G P Q Y Z : Rows) (x y : J) :
    sameTrace44 D true (exchangeBlock44 G P Q Y Z) x y=
      ∑ l,pos44 l x*pos44 l y*(∑ i,innerPair44 D Y Z i*exchange44 P Q G i l) := by
  simp only [sameTrace44,exchangeBlock44,block44_entry,mul_sum]
  rw [swap44_sums,sum_comm]
  simp only [innerPair44,sum_mul,mul_sum]
  refine sum_congr rfl fun l _ => sum_congr rfl fun i _ =>
    sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  simp
  ring

end
end SlabHeat3D.EulerSum
