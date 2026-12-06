import SlabHeat3D.Polar207Retained
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

variable {n M : ℕ} [NeZero M] {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4) (B : ℝ)
local notation "J" => SlabCoord (Site n M)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "R₀" => growingWindows B n
local notation "w₀" => fun η => paperWeights R₀ (fun _ => 1) (η/n)
local notation "Y" => fun η => layerY U R₀ (w₀ η)
local notation "X" => fun η => nextLayerX U R₀ (w₀ η)
local notation "O" => physicalGrade p zero_le_one a U
local notation "S₀" => fun η => sourceRead (M:=M) ν 1 ε (B*n) (η/n)

/-- The mean at l=i+2 with the power from (210). -/
def mean210 (η : ℝ) (x : ComplexSlots J 2) (i : ℕ) :=
  (ε:ℂ)^i*S₀ η (O (layerMean U (R₀ (i+1)) (η/n) (X η x (i+1))))

/-- Static contribution at l=j+1, including the initial fourth term. -/
def static210 (η : ℝ) (x : ComplexSlots J 2) (j : ℕ) :=
  let y : ComplexSlots J (layerPred j+3) := Y η x (j+1)
  (ε:ℂ)^(j+1)*(if j=0 then 6*S₀ η (O (action197 U 0 false y))
    else S₀ η (O (shiftMap199 (star194 U ν ε) U y)))

def diagonal210 (η : ℝ) (x : ComplexSlots J 2) (j : ℕ) :=
  (ε:ℂ)^(j+1)*S₀ η (O (slots203 (Y η x (j+1)) (D206 ν)))

/-- The true source paired with W_L in R23 §6. -/
def paper210 (L : ℕ) (η : ℝ) (x : ComplexSlots J 2) :=
  (∑ i ∈ range (L-1),mean210 p a s B η x i)+
    ∑ j ∈ range L,diagonal210 p a s B η x j

theorem piece_eq210 (hn : 0<n) (hb : 0≤B) (η : ℝ) (x : ComplexSlots J 2) (i : ℕ) :
    static210 p a s B η x i+piece199 p a s B η x i=
      mean210 p a s B η x i+static210 p a s B η x (i+1)+
        retained207 p a s B η x i+diagonal210 p a s B η x i := by
  let f := grade200 (M:=M) (k:=layerPred (i+1)+2) p a s hn
    (mul_nonneg hb (Nat.cast_nonneg n)) (η/n)
  let u := layerMean U (R₀ (i+1)) (η/n) (X η x (i+1))
  let v := shiftMap199 (star194 U ν ε) U (Y η x (i+2))
  have e : piece199 p a s B η x i=(ε:ℂ)^i*
      (f u+(ε:ℂ)^2*f v-6*(ε:ℂ)*S₀ η (O (back199 p a s B η x (i+1)))) := by
    rw [←smul_eq_mul ((ε:ℂ)^2) (f v),←map_smul,←map_add]
    rfl
  rw [e]
  have alg (t b d : ℂ) :
      (ε:ℂ)^(i+1)*t+(ε:ℂ)^i*(f u+(ε:ℂ)^2*f v-6*(ε:ℂ)*b)=
      (ε:ℂ)^i*f u+(ε:ℂ)^(i+1+1)*f v+(ε:ℂ)^(i+1)*(t-6*b-d)+(ε:ℂ)^(i+1)*d := by
    simp only [pow_succ]
    ring
  simp only [static210,Nat.succ_ne_zero,↓reduceIte]
  apply alg

end
end SlabHeat3D.EulerSum
