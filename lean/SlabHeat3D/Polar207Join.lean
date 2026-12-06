import SlabHeat3D.Polar207Layer
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

open scoped ComplexConjugate
variable {n M : ℕ} [NeZero M] {ν : ℝ}
local notation "I" => Site n M
local notation "J" => SlabCoord I
variable {ε B : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "Y" => fun η x j => layerY U (growingWindows B n) (paperWeights (growingWindows B n) (fun _ => 1) (η/n)) x (j+1)

/-- The exact signed difference required for each retained layer of (210).
The descent is from the next layer, including at j=0. -/
def retained207 (B η : ℝ) (x : ComplexSlots J 2) (j : ℕ) :=
  let y : ComplexSlots J (layerPred j+3) := layerY U (growingWindows B n)
    (paperWeights (growingWindows B n) (fun _ => 1) (η/n)) x (j+1)
  let read := fun v : ComplexSlots J (layerPred j+3) =>
    sourceRead ν 1 ε (B*n) (η/n) (physicalGrade p zero_le_one a U v)
  (ε:ℂ)^(j+1)*((if j=0 then 6*read (action197 U 0 false y)
    else read (shiftMap199 (star194 U ν ε) U y))-
    6*read (back199 p a s B η x (j+1))-read (slots203 y (D206 ν)))

theorem retained_eq207 (hn : 0<n) (hb : 0≤B) (η : ℝ) (x : ComplexSlots J 2) (j : ℕ) :
    paired203 p a s B η x j+correction207 p a s B η x j=retained207 p a s B η x j := by
  let y : ComplexSlots J (layerPred j+3) := Y η x j
  let f := grade200 (M:=M) (k:=layerPred j+2) p a s hn (mul_nonneg hb (Nat.cast_nonneg n)) (η/n)
  have e : correction207 p a s B η x j=(ε:ℂ)^(j+1)*
      (f (slots203 y (localMatrix203 U B))-f (slots203 y (D206 ν))) := by
    rw [←map_sub,←map_sub]
    rfl
  rw [paired_eq203 p a s hn hb,e,retained207]
  dsimp only
  rw [←mul_add]
  congr 1
  apply (show ∀ z : ℂ,z-f (slots203 y (localMatrix203 U B))+
    (f (slots203 y (localMatrix203 U B))-f (slots203 y (D206 ν)))=z-f (slots203 y (D206 ν))
    from fun _ => by abel)

end
end SlabHeat3D.EulerSum
