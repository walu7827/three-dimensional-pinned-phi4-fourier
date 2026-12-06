import SlabHeat3D.Cut148Faces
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

def atom148 (V : Root) (A : Mat) (t : ℝ) (i l : S) (v : Fin 4) : ComplexSlots J 6 :=
  fourLabelRows V A t i v (.inr l) • attachThree (energyPositionRow V⁻¹ l)
    (rowTensor (fun r : Fin 3 => fourLabelRows V A t i (pairedTail v r)))

theorem atom148_layout (V : Root) (A : Mat) (t : ℝ) (i l : S) (v : Fin 4)
    (j : Fin 3) (z : Fin 3 → J) (b c d : J) :
    let F := fourLabelRows V A t i
    atom148 V A t i l v (layout148 J j (z,b,c,d))=
      F v (.inr l)*((∏ r,energyPositionRow V⁻¹ l (z r):ℝ):ℂ)*
        F (pairedTail v j) b*F (pairedTail v (pairedTail j 0)) c*F (pairedTail v (pairedTail j 1)) d := by
  intro F
  have e : (∏ r,energyPositionRow V⁻¹ l (z r):ℝ)=
      energyPositionRow V⁻¹ l (z 0)*energyPositionRow V⁻¹ l (z 1)*energyPositionRow V⁻¹ l (z 2) :=
    Fin.prod_univ_three _
  simp only [atom148,Pi.smul_apply,smul_eq_mul,attachThree,attachLeg,slotTail,rowTensor,
    Fin.prod_univ_three,e,Complex.ofReal_mul]
  let q := fun b => (energyPositionRow V⁻¹ l b:ℂ)
  fin_cases j
  · change F v (.inr l)*(q (z 0)*(q (z 1)*(q (z 2)*
      (F (pairedTail v 0) b*F (pairedTail v 1) c*F (pairedTail v 2) d))))=_
    change _=F v (.inr l)*(q (z 0)*q (z 1)*q (z 2))*F (pairedTail v 0) b*
      F (pairedTail v 1) c*F (pairedTail v 2) d
    ring
  · change F v (.inr l)*(q (z 0)*(q (z 1)*(q (z 2)*
      (F (pairedTail v 0) c*F (pairedTail v 1) b*F (pairedTail v 2) d))))=_
    change _=F v (.inr l)*(q (z 0)*q (z 1)*q (z 2))*F (pairedTail v 1) b*
      F (pairedTail v 0) c*F (pairedTail v 2) d
    ring
  · change F v (.inr l)*(q (z 0)*(q (z 1)*(q (z 2)*
      (F (pairedTail v 0) d*F (pairedTail v 1) c*F (pairedTail v 2) b))))=_
    change _=F v (.inr l)*(q (z 0)*q (z 1)*q (z 2))*F (pairedTail v 2) b*
      F (pairedTail v 1) c*F (pairedTail v 0) d
    ring

end
end SlabHeat3D.EulerSum
