import SlabHeat3D.Inner148Labels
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
local notation "Four" => Fin 4 → J

local notation "Rows" => S → J → ℂ
local notation "R" => fourLabelRows

def triple148 (V : Root) (Y : Rows) : ComplexSlots J 4 :=
  fun x => ∑ l,posQuartic148 V l (x 0)*posQuartic148 V l (x 1)*posQuartic148 V l (x 2)*Y l (x 3)

def innerDiag148 (V : Root) (D A : Mat) (t : ℝ) (v : Fin 4) (j : Fin 3) (i : S) :=
  cPair D (R V A t i (pairedTail v (j.succAbove 0))) (R V A t i (pairedTail v (j.succAbove 1)))

/-- R17 §2. Transpose the momentum edge, read the diagonal and
attach the remaining propagated row. -/
def innerStep148 (V : Root) (D A : Mat) (t : ℝ) (v : Fin 4) (j : Fin 3) : Rows :=
  fun l b => ∑ i,link148 V A t v i l*(innerDiag148 V D A t v j i*R V A t i (pairedTail v j) b)

def innerRows148 (V : Root) (D A : Mat) (t : ℝ) : Rows :=
  ∑ j,∑ v,innerStep148 V D A t v j

theorem innerPoint148 (V : Root) (D A : Mat) (t : ℝ) (j : Fin 3) (x : Four) :
    singlePair148 D (labelledSixth V A t) (innerPair148 j) x=
      ∑ v,triple148 V (innerStep148 V D A t v j) x := by
  rw [singlePair148_point]
  refine sum_congr rfl fun v _ => ?_
  rw [←(sites148 S).symm.sum_comp,Fintype.sum_prod_type,sum_comm]
  unfold triple148 innerStep148
  refine sum_congr rfl fun l _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  let f := (sites148 S).symm (i,l)
  let F := legs148 V A t v
  have e (r : Fin 3) : F (last148 r) (f (place148 (last148 r)))=R V A t i (pairedTail v r) := by
    fin_cases r <;> rfl
  have q : atPair148 D F f (innerPair148 j)=innerDiag148 V D A t v j i := by
    rw [atPair148,innerPair148_order,innerPair148_order,e,e]
    rfl
  have h : rowTensor (contracted148 F f (innerPair148 j)) x=
      posQuartic148 V l (x 0)*posQuartic148 V l (x 1)*posQuartic148 V l (x 2)*
        R V A t i (pairedTail v j) (x 3) := by
    simp only [rowTensor,Fin.prod_univ_four,contracted148,innerFree148_order]
    rw [←e j]
    rfl
  change link148 V A t v i l*atPair148 D F f (innerPair148 j)*
    rowTensor (contracted148 F f (innerPair148 j)) x=_
  rw [q,h]
  ring

theorem innerRows148_cont (V : Root) (D A : Mat) (l : S) (b : J) :
    Continuous (fun t => innerRows148 V D A t l b) := by
  simp only [innerRows148,Finset.sum_apply,innerStep148,innerDiag148,link148,cPair]
  repeat' first | apply continuous_finset_sum _; intro _ _ | apply Continuous.mul
                | exact continuous_const | exact row148_cont _ _ _ _ _

end
end SlabHeat3D.EulerSum
