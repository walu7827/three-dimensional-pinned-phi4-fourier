import SlabHeat3D.Layer191Labels
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
variable {n M : ℕ} [NeZero M]
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
open Matrix

variable (V : Matrix (Site n M) (Site n M) ℝ) (B ξ : ℝ) (x : ComplexSlots (SlabCoord (Site n M)) 2)
local notation "R₀" => growingWindows B n
local notation "w" => paperWeights R₀ (fun _ => 1) ξ
local notation "z" => ((Real.sqrt n : ℂ)⁻¹)

private theorem v191_step (j : ℕ) :
    symSlots (∑ t,v191 V B ξ x (j+1) t)=
      z • layerIntegral V (R₀ j) (w j) (symSlots (∑ t,u191 V B ξ x j t)) := by
  have hw := paper_weight_mem (R:=R₀) ξ (memLp_const (1:ℂ)) j
  change symSlots (∑ t : Path191 (j+1),z • layerIntegral V (R₀ j) (w j)
    (u191 V B ξ x j t))=_
  rw [←Finset.smul_sum,sym_slots_smul,layer_average V hw,layer_sum V hw]

/-- R22 (191) on the actual sequence of R21 windows. Reassemble only
after summing all choices of the differentiated slot. In the second
identity j+1 is the incoming paper layer, so its power is j. -/
theorem normalized191 (j : ℕ) :
    symSlots (∑ t,v191 V B ξ x j t)=z^j • symSlots (layerY V R₀ w x j) ∧
    symSlots (∑ t,u191 V B ξ x j t)=z^j • nextLayerX V R₀ w x j := by
  have step (i : ℕ) (h : symSlots (∑ t,v191 V B ξ x i t)=
      z^i • symSlots (layerY V R₀ w x i)) :
      symSlots (∑ t,u191 V B ξ x i t)=z^i • nextLayerX V R₀ w x i := by
    rw [u191_sum,←raise_sym_slots,h]
    have e := map_smul (complexRaiseMap V⁻¹) (z^i) (symSlots (layerY V R₀ w x i))
    change complexRaise V⁻¹ (z^i • symSlots (layerY V R₀ w x i))=
      z^i • complexRaise V⁻¹ (symSlots (layerY V R₀ w x i)) at e
    rw [e,raise_sym_slots,nextLayerX]
  suffices h : symSlots (∑ t,v191 V B ξ x j t)=z^j • symSlots (layerY V R₀ w x j) from
    ⟨h,step j h⟩
  induction j with
  | zero =>
    change symSlots (∑ _ : Unit,x)=z^0 • symSlots x
    simp
  | succ j ih =>
    have hw := paper_weight_mem (R:=R₀) ξ (memLp_const (1:ℂ)) j
    have h : symSlots (nextLayerX V R₀ w x j)=nextLayerX V R₀ w x j := by
      rw [nextLayerX,raise_average,sym_slots_smul,sym_slots_twice]
    rw [v191_step,step j ih,layer_smul V hw,smul_smul,pow_succ',layerY]
    change _=_ • symSlots (layerIntegral V (R₀ j) (w j) (nextLayerX V R₀ w x j))
    rw [←layer_average V hw,h]

/-- For every positive layer the reassembled tensor is Y itself
with the factor n^(-l/2). Only the quadratic seed could lack symmetry. -/
theorem propagated191 (j : ℕ) :
    symSlots (∑ t,v191 V B ξ x (j+1) t)=z^(j+1) • layerY V R₀ w x (j+1) := by
  have hw := paper_weight_mem (R:=R₀) ξ (memLp_const (1:ℂ)) j
  rw [(normalized191 V B ξ x _).1,layerY,layer_raise V hw,sym_slots_smul,sym_slots_twice]

end
end SlabHeat3D.EulerSum
