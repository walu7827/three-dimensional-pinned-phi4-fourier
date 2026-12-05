import SlabHeat3D.LayerSize
namespace SlabHeat3D
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false

open scoped Matrix
variable {n M k d l : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "V" => slabVolume n M
local notation "Mat" => Matrix (Site n M) (Site n M) ℝ
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg he hs
open Set
variable {R : ℝ}
local notation "μ" => volume.restrict (Icc (0:ℝ) R)

theorem raised_first_pair {D C h : ℝ} (hp : 0≤h) (hr : h≤D-R) (hc : 0<C)
    (decay : ∀ r ∈ Icc (0:ℝ) D,positionMaximum U U⁻¹ r≤C*(1+r)^(-((7:ℝ)/6)))
    {w : ℝ → ℂ} (hw : MemLp w 2 μ) (K : ComplexSlots J 2) :
    pairAtTime U h (layerIntegral U R w (complexRaise U⁻¹ K))≤
      2*(freshCost ν g C*markIntegral R w*layerSize K) := by
  rw [layer_raise U hw]
  apply (pair_time_smul _ _ _ _).trans
  rw [rise_multiplicity,show ((1:ℕ):ℝ)+1=2 by norm_num]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply (sym_slots_pair _ _ _).trans
  apply (first_triple_pair hν hg he hs hp hr hc decay hw
    (complexMomentumSlice (symSlots K))).trans
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (fresh_cost_pos hg hc).le (mark_integral_nonneg _ _))
  exact (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (slice_mass_le (symSlots K)))
    (Real.sqrt_nonneg _)).trans (sym_layer_size K)

/-- The maximum covers every choice after symmetrization. Only the
degree of the input multiplies the two alternatives. -/
theorem raised_layer_pair {D C H h : ℝ} (hR : 0<R) (hp : 0≤h) (hr : h≤D-R) (hc : 0<C)
    (decay : ∀ r ∈ Icc (0:ℝ) D,positionMaximum U U⁻¹ r≤C*(1+r)^(-((7:ℝ)/6)))
    {w : ℝ → ℂ} (hw : MemLp w 2 μ) (unit : ∀ᵐ t ∂μ,‖w t‖≤1)
    (K : ComplexSlots J (k+1)) (prev : ∀ u ∈ Icc (0:ℝ) D,pairAtTime U u K≤H) :
    pairAtTime U h (layerIntegral U R w (complexRaise U⁻¹ K))≤
      ((k:ℝ)+1)*max (freshCost ν g C*markIntegral R w*layerSize K)
        (threeCost ν C*Real.sqrt R*H) := by
  rw [layer_raise U hw]
  apply (pair_time_smul _ _ _ _).trans
  rw [rise_multiplicity]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (sym_slots_pair _ _ _).trans
  apply (raw_rise_pair hν hg he hs hR hp hr hc decay hw unit (symSlots K)
    (fun u hu => (sym_slots_pair U u K).trans (prev u hu))).trans
  exact max_le_max (mul_le_mul_of_nonneg_left (sym_layer_size K)
    (mul_nonneg (fresh_cost_pos hg hc).le (mark_integral_nonneg _ _))) le_rfl

theorem direct_raise_size (K : ComplexSlots J (k+1)) :
    layerSize (complexRaise U⁻¹ K)≤((k:ℝ)+1)*Real.sqrt ((1/ν^2)^3)*layerSize K := by
  have inv := (physical_energy_root_inverse (n:=n) (M:=M) hν hg he hs).2.2
  have b := slot_raise_bound (d:=k) U⁻¹ (show 0≤1/ν^2 by positivity)
    (fun z => by rw [show U⁻¹ᵀ=U⁻¹ from inv]; exact physical_energy_inverse_root_bound hν hg he hs z)
  have q : cMass (complexRaise U⁻¹ K)≤((k:ℝ)+1)^2*(1/ν^2)^3*cMass K := by
    rw [c_mass_parts,c_mass_parts,mul_add]
    change legMass (Complex.re ∘ complexRaise U⁻¹ K)+legMass (Complex.im ∘ complexRaise U⁻¹ K)≤_
    rw [complex_raise_re,complex_raise_im]
    exact add_le_add (b (Complex.re ∘ K)) (b (Complex.im ∘ K))
  have h := Real.sqrt_le_sqrt q
  rw [Real.sqrt_mul (by positivity),Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity)] at h
  rw [layerSize,layerSize,←mul_div_assoc]
  exact div_le_div_of_nonneg_right h (Real.sqrt_nonneg _)

end
end SlabHeat3D
