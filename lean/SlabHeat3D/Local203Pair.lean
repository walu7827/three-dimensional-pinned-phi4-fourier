import SlabHeat3D.Local203Sequence
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192

variable {n M k : ℕ} [NeZero M] {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "J" => SlabCoord (Site n M)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
variable {B : ℝ}
local notation "R₀" => growingWindows B n
local notation "w₀" => fun η => paperWeights R₀ (fun _ => 1) (η/n)
local notation "Y₀" => fun η => layerY U R₀ (w₀ η)

/-- Undo linearity to exhibit the actual signed terms paired in (199).
The return comes from the next layer even when j=0. -/
theorem paired_eq203 (hn : 0<n) (hb : 0≤B) (η : ℝ) (x : ComplexSlots J 2) (j : ℕ) :
    let y : ComplexSlots J (layerPred j+3) := Y₀ η x (j+1)
    let read := fun v : ComplexSlots J (layerPred j+3) =>
      sourceRead ν 1 ε (B*n) (η/n) (physicalGrade p zero_le_one a U v)
    paired203 p a s B η x j=(ε:ℂ)^(j+1)*
      ((if j=0 then 6*read (action197 U 0 false y)
        else read (shiftMap199 (star194 U ν ε) U y))-
        6*read (back199 p a s B η x (j+1))-
        read (slots203 y (localMatrix203 U B))) := by
  intro y read
  let f := grade200 (M:=M) (k:=layerPred j+2) p a s hn
    (show 0≤B*(n:ℝ) by positivity) (η/n)
  let r : ComplexSlots J (layerPred j+3) := back199 p a s B η x (j+1)
  change (ε:ℂ)^(j+1)*f (slotsMap203 (old203 U ν ε j) y-(6:ℂ) • r-
    slotsMap203 (localMatrix203 U B) y)=_
  rw [old_eq203,map_sub,map_sub,map_smul,smul_eq_mul]
  split
  · rw [map_smul,smul_eq_mul]
    rfl
  · rfl

end
end SlabHeat3D.EulerSum
