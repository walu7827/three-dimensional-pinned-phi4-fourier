import SlabHeat3D.Slice194Mass
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Filter
open scoped Matrix Topology ComplexConjugate
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192

variable {n M : ℕ} [NeZero M] {l : ℕ}
local notation "V" => slabVolume n M
local notation "X" => ComplexSlots (SlabCoord (Site n M)) (l+1)
open Fin.CommRing
open scoped Matrix.Norms.L2Operator
local notation "S" => symmetricTensors (SlabCoord (Site n M)) (l+1)

theorem dual194 (Y : S) (X₀ : X) {r : ℝ} (rp : 0≤r)
    (weak : ∀ H : S,‖∑ i,conj (H.val i)*(Y.val-X₀) i‖/V≤r*layerSize H.val)
    (Z₁ : S) : layerSize (Y-Z₁).val≤r+layerSize (X₀-Z₁.val) := by
  let H := Y-Z₁
  have vp : 0<V := slab_volume_pos
  have hp := layer_size_nonneg H.val
  have w : ‖∑ i,conj (H.val i)*(X₀-Z₁.val) i‖/V≤layerSize (X₀-Z₁.val)*layerSize H.val := by
    have e := return_dot_norm (fun i => conj (H.val i)) (X₀-Z₁.val)
    rw [show cLength (fun i => conj (H.val i))=cLength H.val by simp [cLength,cMass]] at e
    rw [layerSize,layerSize,div_mul_div_comm,←sq,Real.sq_sqrt vp.le,mul_comm]
    exact div_le_div_of_nonneg_right e vp.le
  have q : layerSize H.val^2≤(r+layerSize (X₀-Z₁.val))*layerSize H.val := by
    rw [add_mul]
    refine le_trans ?_ (add_le_add (weak H) w)
    rw [←add_div]
    refine le_trans ?_ (div_le_div_of_nonneg_right (norm_add_le _ _) vp.le)
    rw [←sum_add_distrib]
    simp only [←mul_add,←Pi.add_apply,sub_add_sub_cancel]
    change layerSize H.val^2≤‖∑ i,conj (H.val i)*H.val i‖/V
    simp only [Complex.conj_mul',←Complex.ofReal_pow,←Complex.ofReal_sum,Complex.norm_real,
      Real.norm_eq_abs,layerSize,div_pow,c_length_sq,
      Real.sq_sqrt vp.le]
    exact le_of_eq (congrArg (· / V) (abs_of_nonneg (c_mass_nonneg H.val)).symm)
  rcases hp.eq_or_lt with e|e
  · exact e.ge.trans (add_nonneg rp (layer_size_nonneg _))
  rw [sq] at q
  exact le_of_mul_le_mul_right q e

end
end SlabHeat3D.EulerSum
