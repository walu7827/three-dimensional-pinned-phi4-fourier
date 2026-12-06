import SlabHeat3D.Energy220Pair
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
open PacketTopology Fin.CommRing
open scoped ComplexConjugate Interval
local notation "G" => Matrix J J ℝ
local notation "X" => ComplexSlots J (k+1)
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "W" => hartreeEnergyRoot n M p zero_le_one a s
local notation "C" => (energyDriftMatrix W)ᵀ
local notation "Λ" => (lossBoard220 (n:=n) (M:=M) ν)
local notation "L" => ((k+1:ℕ):ℝ)
local notation "F" => (Nat.factorial (k+1):ℝ)

/-- (220), last line before specializing the tensor. Only the open to
periodic transfer costs an additive error. -/
theorem poly_energy220 (P Q : RealPoly211) (x : X) {b t δ : ℝ}
    (size : layerSize x≤b)
    (approx : ‖D206 ν-board211 P Q ((bareSpin ν : G)ᵀ)‖≤δ)
    (tr : ∀ h,layerSize (leg194 (board211 P Q C-board211 P Q (bareSpin ν)ᵀ) h x)≤t) :
    energy220 x (slots203 x (board211 P Q C))≤
      -energy220 x (slots203 x Λ)+L*δ*energy220 x x+(F*b*L)*t := by
  have xp : 0≤layerSize x := pack_norm204 x ▸ norm_nonneg _
  have fp : 0≤F := by positivity
  have lp : 0≤L := by positivity
  let A := board211 P Q ((bareSpin ν : G)ᵀ)
  have e := energy_bound220 x (slots203 x (board211 P Q C-A))
  have e₁ : energy220 x (slots203 x (board211 P Q C-A))≤(F*b*L)*t :=
    (le_abs_self _).trans (e.trans (calc
      _ ≤ F*b*(L*t) := mul_le_mul (mul_le_mul_of_nonneg_left size fp)
        (legs_bound220 _ x tr) (layer_size_nonneg _) (mul_nonneg fp (xp.trans size))
      _ = _ := by ring))
  have d : ‖A-D206 ν‖≤δ := (norm_sub_rev ..).le.trans approx
  have e₂ : energy220 x (slots203 x (A-D206 ν))≤L*δ*energy220 x x := by
    refine (le_abs_self _).trans ((energy_bound220 ..).trans ?_)
    rw [energy_self220]
    calc
      _ ≤ F*layerSize x*(L*(‖A-D206 ν‖*layerSize x)) :=
        mul_le_mul_of_nonneg_left (slots_size219 ..) (by positivity)
      _ ≤ F*layerSize x*(L*(δ*layerSize x)) := by gcongr
      _ = _ := by ring
  rw [map_sub,map_sub] at e₁ e₂
  rw [energy_loss220 p] at e₂
  linarith

end
end SlabHeat3D.EulerSum
