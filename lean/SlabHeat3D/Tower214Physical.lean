import SlabHeat3D.Tower214Product
import SlabHeat3D.Tower214Seed
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology Interval ContDiff
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

variable {n M l : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "W" => hartreeEnergyRoot n M p zero_le_one a s

local notation "Y" => complexObservable p zero_le_one a W
local notation "Lo" => layerDown p zero_le_one a
local notation "Mid" => layerSame p zero_le_one a
local notation "N" => (n:ℝ)

/-- Substitute (214) in the actual finite identity (221). The source
has precisely the old degree used by (211). Only the top raise remains. -/
theorem balance214 (hn : 0<n) {B : ℝ} (hb : 0≤B) (P Q : RealPoly211) (K m : ℕ)
    (x : ComplexSlots J (layerPred l+3)) (g : ℝ → ℂ) (c : Continuous g) :
    let H := start214 (l:=l) x
    let A := drift214 W ε P Q
    let D := fun i => generator214 l K i A
    let Z := state214 W ε P Q K H g
    let z := slotTower p zero_le_one a B W W⁻¹ D (fun t => g t • H) (c.smul continuous_const)
    let b := fun i t => Y (N • slots203 (Z i t) A - damping214 l K i • Z i t)
    let F := slabRead (n:=n) (M:=M) ν 1 ε B
    0=F (fun t => Y (g t • x))-N • F (Lo (z 0))+
      (∑ i ∈ Finset.range m,F (b i-N • Mid (z i)-N • Lo (z (i+1))))+
      F (b m-N • Mid (z m))-
      (N*ε) • F (fun t => Y (complexRaise W⁻¹ (Z m t))) := by
  intro H A D Z z b F
  have h := physical_slot_identity p zero_le_one a hn s hb m D (fun t => g t • H)
    (c.smul continuous_const)
  have q : (fun t => Y (g t • x))=(fun t => Y (g t • H)) :=
    funext fun t => (read_start214 p a s (l:=l) x (g t)).symm
  rw [q]
  exact h

end
end SlabHeat3D.EulerSum
