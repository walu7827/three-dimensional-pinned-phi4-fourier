import SlabHeat3D.SectorBound
import SlabHeat3D.SlotEstimates
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open ProbabilityTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory
variable {X : Type*} {d : ℕ}
local notation "J" => SlabCoord X

variable [Fintype X]
local notation "Arr" => SlotArray (SlabCoord X)
variable {D : ∀ k,SlotArray (SlabCoord X) (k+1) → SlotArray (SlabCoord X) (k+1)}

def PositionPairBound (V : ℝ) (T : Arr d → Arr d) (δ : ℝ) : Prop :=
  ∀ a b,SlotSymmetric a → SlotSymmetric b → PositionOnly a → PositionOnly b →
    |slotMetric V a (T b)|≤δ*slotSize V a*slotSize V b

theorem slot_size_le_iff {V δ : ℝ} (hv : 0<V) (hd : 0≤δ) (a b : Arr d) :
    slotSize V a≤δ*slotSize V b ↔ slotSq a≤δ^2*slotSq b := by
  have s : 0≤slotSize V a := Real.sqrt_nonneg _
  have t : 0≤slotSize V b := Real.sqrt_nonneg _
  rw [←sq_le_sq₀ s (mul_nonneg hd t),slot_size_sq hv,mul_pow,slot_size_sq hv,
    slot_metric_self,slot_metric_self,←mul_div_assoc,div_le_div_iff_of_pos_right hv,
    mul_left_comm (δ^2),mul_le_mul_iff_right₀ (by positivity : 0<(d.factorial:ℝ))]

theorem compatible_position_square (h : MomentumCompatible D) {V δ : ℝ} (hv : 0<V) (hd : 0≤δ)
    (p : PositionPairBound V (D d) δ) : PositionSquareBound (D d) δ := by
  intro b hb pb
  have q := (le_abs_self _).trans (p _ b (h.symm d b hb) hb (compatible_position_only h hb pb) pb)
  rw [←slot_size_sq hv,sq,mul_comm δ,mul_assoc] at q
  apply (slot_size_le_iff hv hd _ _).mp
  by_cases z : slotSize V (D d b)≤0
  · exact z.trans (mul_nonneg hd (Real.sqrt_nonneg _))
  exact le_of_mul_le_mul_left q (lt_of_not_ge z)

theorem compatible_pair_bound (h : MomentumCompatible D) {V δ : ℝ} (hv : 0<V) (hd : 0≤δ)
    (p : ∀ k≤d,PositionPairBound V (D k) δ)
    (a b : Arr (d+1)) (hb : SlotSymmetric b) :
    |slotMetric V a (D d b)|≤δ*slotSize V a*slotSize V b := by
  have t := compatible_square_bound h
    (fun k hk => compatible_position_square h hv hd (p k hk)) hb
  have r := (slot_size_le_iff hv hd _ _).mpr t
  exact (slot_metric_abs hv _ _).trans ((mul_le_mul_of_nonneg_left r
    (show 0≤slotSize V a from Real.sqrt_nonneg _)).trans_eq (by ring))


end
end SlabHeat3D
