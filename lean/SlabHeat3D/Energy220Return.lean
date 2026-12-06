import SlabHeat3D.Energy220Rows
import SlabHeat3D.Energy220Transfer
import SlabHeat3D.Energy220Adjoint
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology NNReal ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 8192

variable {n M k : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "Mat" => Matrix I I ℝ
open PacketTopology Fin.CommRing
open scoped ComplexConjugate Interval
local notation "G" => Matrix J J ℝ
local notation "X" => ComplexSlots J (k+1)
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "W" => hartreeEnergyRoot n M p zero_le_one a s
local notation "C" => (energyDriftMatrix W)ᵀ
local notation "T" => (infiniteBoard205 (n:=n) (M:=M) ν)
local notation "Z" => (Z206 (n:=n) (M:=M) ν)
local notation "Λ" => (lossBoard220 (n:=n) (M:=M) ν)
local notation "L" => ((k+1:ℕ):ℝ)
local notation "F" => (Nat.factorial (k+1):ℝ)

local notation "R" => (staticExchange220 (n:=n) (M:=M) ν)
local notation "N" => (sampled205 (top220 ν) : G)

theorem pos_bulk220 : pos220*T=N := by
  ext i j
  rw [pos_apply220]
  cases h : packetMomentum i <;>
    simp [infiniteBoard205,sampled205,bareGridLine,top220,h]

theorem pos_leg220 (U : Mat) (B : ℝ) (i : Fin (k+1)) (x : X) :
    layerSize (leg194 ((6:ℝ) • kernel197 U 0 false-N) i x)≤
      layerSize (leg194 (localMatrix203 U (2*B)-T) i x) := by
  rw [←pos_local220 U B,←pos_bulk220,←mul_sub,compose203]
  exact (leg_size202 ..).trans (mul_le_of_le_one_left (layer_size_nonneg _) pos_norm220)

theorem energy_legs220 (A : G) (x : X) {b t : ℝ} (size : layerSize x≤b)
    (h : ∀ i,layerSize (leg194 A i x)≤t) :
    |energy220 x (slots203 x A)|≤F*b*(L*t) :=
  (energy_bound220 ..).trans (mul_le_mul (mul_le_mul_of_nonneg_left size (by positivity))
    (legs_bound220 _ x h) (layer_size_nonneg _) (mul_nonneg (by positivity) ((layer_size_nonneg x).trans size)))

/-- R24 (220). The position row is skew modulo its exchange. Subtract
the full local matrix from it to recover the positive return loss. -/
theorem return_energy220 (B : ℝ) (x : X) {b g t : ℝ}
    (bp : 0≤b) (gp : 0≤g) (size : layerSize x≤b) (zr : ‖Z‖≤g) (rr : ‖R‖≤g)
    (h : layerSize (harmonicAction W x)≤t)
    (adj : layerSize (slots203 x Cᵀ)≤(2*L+1)*t)
    (bulk : ∀ i,layerSize (leg194 (localMatrix203 W (2*B)-T) i x)≤t)
    (ze : ∀ i,layerSize (leg194 (comm207 C Z-(T-D206 ν)) i x)≤t)
    (re : ∀ i,layerSize (leg194 (comm207 C R-comm207 (bareSpin ν)ᵀ R) i x)≤t) :
    |energy220 x (slots203 x (ret218 W B))-energy220 x (slots203 x Λ)|≤
      (4*F*b*L+2*(F*(L*(g*b))*(2*L+1)+F*b*(L*g)))*t := by
  have e := abs_le.mp (energy_legs220 _ x size bulk)
  have f := abs_le.mp (energy_legs220 _ x size (fun i => (pos_leg220 (ν:=ν) W B i x).trans (bulk i)))
  have j := abs_le.mp (energy_legs220 _ x size ze)
  have q := abs_le.mp (energy_legs220 _ x size re)
  have v := abs_le.mp (exchange_energy220 p a s _ x bp gp size zr h adj)
  have w := abs_le.mp (exchange_energy220 p a s _ x bp gp size rr h adj)
  have d := energy_skew220 _ (static_skew220 p) x
  rw [←local_return218] at e
  simp only [map_sub] at e f j q d
  rw [energy_loss220 p] at j
  apply abs_le.mpr
  constructor <;> linarith only [e.1,e.2,f.1,f.2,j.1,j.2,q.1,q.2,v.1,v.2,w.1,w.2,d]

end
end SlabHeat3D.EulerSum
