import SlabHeat3D.Band204Blocks
import SlabHeat3D.Band204Pack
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
local notation "Mat" => Matrix (Site n M) (Site n M) ℝ
local notation "X" => ComplexSlots J (k+1)
local notation "P" => propMatrix192
open Matrix
local notation "D" => (energyDriftMatrix U)ᵀ

local notation "T" => mom204 (mask204 0 : Mat)

private theorem power204 (hn : 0<n) (h : Fin (k+1)) (x : X) :
    inner ℝ (pack204 x) (pack204 (leg194 D h x))= -‖pack204 (leg194 T h x)‖^2 := by
  have idm : Tᵀ*T=T := by
    have e : (mask204 0 : Mat)ᵀ=mask204 0 := diagonal_transpose _
    simp [mom204,fromBlocks_transpose,fromBlocks_multiply,e,mask_mul204 le_rfl]
  have b := pack_adj204 T h x (leg194 T h x)
  rw [←compose203,idm,real_inner_self_eq_norm_sq] at b
  have u := congrArg (mark204 h x) (sym204 p a s hn)
  rw [map_add,map_smul] at u
  change leg194 D h x+leg194 Dᵀ h x=(-2:ℝ) • leg194 T h x at u
  have v := congrArg (fun z => inner ℝ (pack204 x) (pack204 z)) u
  dsimp only at v
  rw [map_add,map_smul,inner_add_right,real_inner_smul_right,pack_adj204 D,
    real_inner_comm (pack204 x),b] at v
  linarith

/-- The integrated face dissipation is exactly half the loss of this leg.
All sums use the original volume normalization. -/
theorem dissipation204 (hn : 0<n) (h : Fin (k+1)) (x : X) :
    2*(∫ t in (0:ℝ)..1,‖pack204 (leg194 (T*P U t) h x)‖^2)=
      layerSize x^2-layerSize (leg194 (P U 1) h x)^2 := by
  let f := fun t => pack204 (leg194 (P U t) h x)
  let g := fun t => pack204 (leg194 (T*P U t) h x)
  have c : Continuous g :=
    continuous_iff_continuousAt.mpr fun t => (leg_deriv204 U T h x t).continuousAt
  have w (t : ℝ) : HasDerivAt (fun v => ‖f v‖^2) ((-2:ℝ)*‖g t‖^2) t := by
    have e := leg_deriv204 U 1 h x t
    simp only [one_mul] at e
    apply e.norm_sq.congr_deriv
    unfold g
    rw [compose203,compose203,power204 p a s hn]
    ring
  have v := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=1)
    (fun t _ => w t) ((continuous_const.mul (c.norm.pow 2)).intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul] at v
  unfold f at v
  rw [prop_zero204,one204,pack_norm204,pack_norm204] at v
  change 2*(∫ t in (0:ℝ)..1,‖g t‖^2)=_
  linarith

theorem dissipation_bound204 (hn : 0<n) (h : Fin (k+1)) (x : X) :
    (∫ t in (0:ℝ)..1,‖pack204 (leg194 (T*P U t) h x)‖^2)≤
      layerSize x*layerSize (propagateSlots U 1 x-x) := by
  let y := propagateSlots U 1 x
  have q : layerSize x^2-layerSize (leg194 (P U 1) h x)^2≤layerSize x^2-layerSize y^2 := by
    unfold layerSize
    simp only [div_pow,c_length_sq,←sub_div]
    exact div_le_div_of_nonneg_right (loss202 p a s zero_le_one h x).2 (sq_nonneg _)
  have le : layerSize y≤layerSize x :=
    div_le_div_of_nonneg_right (Real.sqrt_le_sqrt
      (propagate_contract p zero_le_one a s zero_le_one x)) (Real.sqrt_nonneg _)
  have r := sub201 y (y-x)
  rw [sub_sub_cancel] at r
  have t := mul_le_mul (show layerSize x+layerSize y≤2*layerSize x by linarith)
    (show layerSize x-layerSize y≤layerSize (y-x) by linarith)
    (sub_nonneg.mpr le) (mul_nonneg (by norm_num) (layer_size_nonneg _))
  change _≤layerSize x*layerSize (y-x)
  linarith [dissipation204 p a s hn h x]

end
end SlabHeat3D.EulerSum
