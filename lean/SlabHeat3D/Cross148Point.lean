import SlabHeat3D.Cross148Edge
import SlabHeat3D.Cross148Attach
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

def crossBlock148 (V : Root) (D A : Mat) (t : ℝ) (b : Kept148) (w : Fin 3) (v : Fin 4) :=
  let F := legs148 V A t v
  attachCross148 (crossEdge148 V D A t v w) (posQuartic148 V)
    (F (takeFour148 b 2)) (F (takeFour148 b 3))

theorem crossPair148_point (V : Root) (D A : Mat) (t : ℝ) (b : Kept148)
    (h : count148 b.val=1) (w : Fin 3) (hw : retain148 b 1=last148 w) :
    singlePair148 D (labelledSixth V A t) b=∑ v,crossBlock148 V D A t b w v := by
  funext y
  obtain ⟨m,_,x,z,u⟩ := crossLabels148 b h
  rw [singlePair148_point,Finset.sum_apply]
  refine sum_congr rfl fun v _ => ?_
  rw [←(sites148 S).symm.sum_comp,Fintype.sum_prod_type,crossBlock148,attachCross148_point]
  refine sum_congr rfl fun i _ => sum_congr rfl fun l _ => ?_
  let f := (sites148 S).symm (i,l)
  let R := legs148 V A t v
  have q (j : Fin 6) (e : place148 j=true) : R j (f (place148 j))=posQuartic148 V l := by
    fin_cases j <;> first | rfl | contradiction
  have g : atPair148 D R f b=crossed148 V D A t (pairedTail v w) i l := by
    unfold atPair148
    rw [q _ m,hw]
    fin_cases w <;> rfl
  have d : contracted148 R f b 0=posQuartic148 V l := anchorRow148 V A t v b f
  have e : contracted148 R f b 1=posQuartic148 V l := q _ x
  have r : contracted148 R f b 2=R (takeFour148 b 2) i := by rw [contracted148,z]; rfl
  have k : contracted148 R f b 3=R (takeFour148 b 3) i := by rw [contracted148,u]; rfl
  change link148 V A t v i l*atPair148 D R f b*rowTensor (contracted148 R f b) y=_
  rw [g,rowTensor,Fin.prod_univ_four,d,e,r,k]
  rfl

end
end SlabHeat3D.EulerSum
