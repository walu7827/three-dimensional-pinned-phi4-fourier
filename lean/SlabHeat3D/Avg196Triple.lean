import SlabHeat3D.Avg196Source
import SlabHeat3D.MixedTripleMean
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192

variable {n M k : ℕ} [NeZero M] {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4) {R : ℝ} (ξ : ℝ)
local notation "I" => Site n M
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
variable (y : Site n M → Site n M) (c : Bool)
variable (H : Site n M → ComplexSlots (SlabCoord (Site n M)) k)
local notation "Z" => mixedSlots (lagRow44 U false) (lagRow44 U c ∘ y) H

private theorem row196 (b : Bool) (i : I) : legMass (lagRow44 U b i)≤readingScale ν^2 := by
  have h : ‖(rowMatrix192 U 0 b)ᵀ‖≤readingScale ν := by
    rw [transpose_norm192]
    exact row_norm192 p a s le_rfl b
  have t := array192 h (Pi.single i 1)
  simpa [lagRow44,legMass,rowMatrix192,reading_row_zero,Pi.single_apply,mul_ite,ite_pow] using t

/-- The two returned position legs have the same base. The third
physical leg can have either component. Site weights belong in H. -/
theorem triple_size196 :
    layerSize (symSlots Z)≤readingScale ν^3*stack194 (fun i => layerSize (H i)) := by
  let D := fun i => attachLeg (lagRow44 U false i) (attachLeg (lagRow44 U c (y i)) (H i))
  have eq : Z=send197 U false (fun v i => D i v) := by
    funext v
    simp only [mixedSlots,sum_apply,attachLeg,send197,lagRow44,Function.comp_apply,D]
  have mass (i : I) : cMass (D i)≤readingScale ν^2*(readingScale ν^2*cMass (H i)) := by
    unfold D
    rw [attached_mass,attached_mass]
    exact mul_le_mul (row196 p a s false i)
      (mul_le_mul_of_nonneg_right (row196 p a s c (y i)) (c_mass_nonneg _))
      (mul_nonneg (leg_mass_nonneg _) (c_mass_nonneg _)) (sq_nonneg _)
  have t := send_mass197 p a s false (fun v i => D i v)
  rw [sum_comm] at t
  have z := t.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => mass i) (sq_nonneg _))
  simp only [←mul_sum] at z
  refine (sym_layer_size _).trans ?_
  apply (sq_le_sq₀ (layer_size_nonneg _) (mul_nonneg (pow_nonneg (reading_scale_pos ν).le _)
    (stack_pos194 _))).mp
  rw [eq,mul_pow,stack_layer194,layerSize,div_pow,c_length_sq,Real.sq_sqrt slab_volume_pos.le,
    ←mul_div_assoc]
  exact div_le_div_of_nonneg_right (z.trans_eq (by ring)) slab_volume_pos.le

theorem triple_mean196 (hr : 0<R) {C : ℝ} (hc : 0<C)
    (decay : ∀ r ∈ Icc (0:ℝ) R,positionMaximum U U⁻¹ r≤C*(1+r)^(-((7:ℝ)/6))) :
    layerSize (layerMean U R ξ (symSlots Z))≤
      Real.sqrt (26*(mixedCost44 ν C*(1/ν^2)^2))*stack194 (fun i => layerSize (H i))/Real.sqrt R := by
  have w : MemLp (portPhase ξ) 2 (volume.restrict (Icc (0:ℝ) R)) := by
    have h : Continuous (portPhase ξ) := by unfold portPhase; fun_prop
    rw [memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable]
    exact (h.norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc
  have t := mixed_layer_square p a s (Equiv.refl _) y c hr hc decay w H
  have i : (∫ t in Icc (0:ℝ) R,‖portPhase ξ t‖^2)=R := by
    simp [port_phase_unit,Real.volume_real_Icc,hr.le]
  rw [i] at t
  have cp := mixed_cost_pos (ν:=ν) hc
  rw [layerMean,smul_layer_size,layer_average U w,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
  refine (mul_le_mul_of_nonneg_left (sym_layer_size _) (inv_nonneg.mpr hr.le)).trans ?_
  apply (sq_le_sq₀ (mul_nonneg (by positivity) (layer_size_nonneg _))
    (div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (stack_pos194 _)) (Real.sqrt_nonneg _))).mp
  rw [mul_pow,div_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt hr.le,stack_layer194,
    layerSize,div_pow,c_length_sq,Real.sq_sqrt slab_volume_pos.le]
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right t slab_volume_pos.le)
    (sq_nonneg _)).trans_eq ?_
  field_simp

end
end SlabHeat3D.EulerSum
