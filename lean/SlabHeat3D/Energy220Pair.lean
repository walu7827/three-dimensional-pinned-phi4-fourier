import SlabHeat3D.Energy220Loss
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
local notation "Λ" => (lossBoard220 (n:=n) (M:=M) ν)
local notation "L" => ((k+1:ℕ):ℝ)
local notation "F" => (Nat.factorial (k+1):ℝ)

/-- Real part of the factorial inner product. The packing includes the
inverse square root of the slab volume on each side. -/
def energy220 (x : X) : X →ₗ[ℝ] ℝ where
  toFun y := F * inner ℝ (pack204 x) (pack204 y)
  map_add' y z := by simp [inner_add_right,mul_add]
  map_smul' r y := by simp [real_inner_smul_right,mul_left_comm]

theorem energy_self220 (x : X) : energy220 x x=F*layerSize x^2 := by
  change F * inner ℝ _ _=_
  rw [real_inner_self_eq_norm_sq,pack_norm204]

theorem energy_bound220 (x y : X) :
    |energy220 x y|≤F*layerSize x*layerSize y := by
  change |F * inner ℝ _ _|≤_
  rw [abs_mul,abs_of_nonneg (by positivity : 0≤F),mul_assoc,←pack_norm204,←pack_norm204]
  exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm ..) (by positivity)

theorem energy_adj220 (A : G) (x y : X) :
    energy220 x (slots203 y A)=energy220 y (slots203 x Aᵀ) := by
  change F * inner ℝ (pack204 x) (pack204 (∑ h,leg194 A h y))=
    F * inner ℝ (pack204 y) (pack204 (∑ h,leg194 Aᵀ h x))
  simp only [map_sum,inner_sum,pack_adj204]
  congr 1
  exact sum_congr rfl (fun _ _ => real_inner_comm ..)

theorem energy_skew220 (A : G) (ha : Aᵀ= -A) (x : X) :
    energy220 x (slots203 x A)=0 := by
  have e := energy_adj220 A x x
  rw [ha,map_neg,map_neg] at e
  linarith

include p in
theorem energy_loss220 (x : X) :
    energy220 x (slots203 x (D206 ν))= -energy220 x (slots203 x Λ) := by
  have e := energy_skew220 _ (diagonal_skew220 (n:=n) (M:=M) p) x
  rw [map_add,map_add] at e
  exact eq_neg_of_add_eq_zero_left e

theorem legs_bound220 (A : G) (x : X) {t : ℝ}
    (h : ∀ i,layerSize (leg194 A i x)≤t) :
    layerSize (slots203 x A)≤L*t := by
  change layerSize (∑ i,leg194 A i x)≤_
  refine (sum_size198 _).trans ?_
  simpa only [card_univ,Fintype.card_fin,nsmul_eq_mul] using
    sum_le_card_nsmul univ _ _ (fun i _ => h i)

end
end SlabHeat3D.EulerSum
