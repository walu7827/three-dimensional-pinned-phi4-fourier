import SlabHeat3D.Join199Return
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

variable (B : ℝ)
local notation "R₀" => growingWindows B n
local notation "w₀" => fun η => paperWeights R₀ (fun _ => 1) (η/n)
local notation "O" => physicalGrade p zero_le_one a U
local notation "S₀" => fun η => sourceRead (M:=M) ν 1 ε (B*n) (η/n)

local notation "P₀" => selectedMap196 U
local notation "M₀" => shiftMap199 (star194 U ν ε) U

local notation "Y₀" => fun η => layerY U R₀ (w₀ η)
local notation "X₀" => fun η => nextLayerX U R₀ (w₀ η)

/-- One summand of (199), paper layer l=i+2. -/
def piece199 (η : ℝ) (x : ComplexSlots J 2) (i : ℕ) :=
  let j := i+1
  let avg := layerMean U (R₀ j) (η/n) (X₀ η x j)
  let y : ComplexSlots J (layerPred j+3) := Y₀ η x (j+1)
  (ε:ℂ)^i*(S₀ η (O (avg+(ε:ℂ)^2 • M₀ y))-
    6*(ε:ℂ)*S₀ η (O (back199 p a s B η x j)))

def paper199 (L : ℕ) (η : ℝ) (x : ComplexSlots J 2) :=
  first199 p a s B η x+∑ i ∈ range (L-1),piece199 p a s B η x i

def downGap199 (η : ℝ) (x : ComplexSlots J 2) (j : ℕ) :=
  (ε:ℂ)^j*S₀ η (O (tripleGap199 p a s B η x j))

/-- Exact signed comparison before taking norms. The mean and the
second-order one-body term stay on the retained side. -/
theorem layer_eq199 (hn : 0<n) (hb : 0≤B) (η : ℝ) (x : ComplexSlots J 2) (i : ℕ) :
    signedLayer p zero_le_one a s (η/n) (B*n) R₀ (fun _ => 1) x i-
      piece199 p a s B η x i-discarded196 p a s B η (i+1) x=
      weightedGap199 p a s B η i x+downGap199 p a s B η x (i+1) := by
  let j := i+1
  let k₀ := layerPred j
  have ht : 0≤B*(n:ℝ) := by positivity
  let f := grade200 (M:=M) (k:=k₀+2) p a s hn ht (η/n)
  let g := grade200 (M:=M) (k:=k₀) p a s hn ht (η/n)
  let avg := layerMean U (R₀ j) (η/n) (X₀ η x j)
  let y : ComplexSlots J (k₀+3) := Y₀ η x (j+1)
  let t := back199 p a s B η x j
  let u := mult197 k₀ • return197 U true (Equiv.refl _) y
  let e := S₀ η (generator199 p a s y)
  change (ε:ℂ)^i*(f avg+e)-(ε:ℂ)^i*(f (avg+(ε:ℂ)^2 • M₀ y)-6*(ε:ℂ)*g t)-
    f ((3*(ε:ℂ)^(i+1)) • selectedDrift U U⁻¹ y)=
    (ε:ℂ)^i*(e-(3*(ε:ℂ)*f (P₀ y)+(ε:ℂ)^2*f (M₀ y)+(ε:ℂ)*g u))+
      (ε:ℂ)^(i+1)*g (u+(6:ℂ) • t)
  rw [selected_apply196]
  simp only [map_add,map_smul,smul_eq_mul,pow_succ]
  ring

end
end SlabHeat3D.EulerSum
