import SlabHeat3D.AverageLayer
import SlabHeat3D.AverageReading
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

/-- The coefficient norm in (177) has volume normalization and no factorial. -/
def layerSize (K : ComplexSlots J k) := cLength K/Real.sqrt V

def timeSize (R : ℝ) (w : ℝ → ℂ) := Real.sqrt (∫ t in Icc (0:ℝ) R,‖w t‖^2)

def threeCost (ν C : ℝ) := Real.sqrt (12*(C*(1/ν^2)^2))

theorem layer_size_nonneg (K : ComplexSlots J k) : 0≤layerSize K :=
  div_nonneg (coeff_nonneg _) (Real.sqrt_nonneg _)

theorem sym_layer_size (K : ComplexSlots J k) : layerSize (symSlots K)≤layerSize K :=
  div_le_div_of_nonneg_right (sym_slots_length K) (Real.sqrt_nonneg _)

theorem smul_layer_size (z : ℂ) (K : ComplexSlots J k) :
    layerSize (z • K)=‖z‖*layerSize K := by
  rw [layerSize,coeff_smul,mul_div_assoc,layerSize]

theorem raw_rise_size (hR : 0<R) {C : ℝ} (hc : 0≤C)
    (decay : ∀ r ∈ Icc (0:ℝ) R,positionMaximum U U⁻¹ r≤C*(1+r)^(-((7:ℝ)/6)))
    {w : ℝ → ℂ} (hw : MemLp w 2 μ) (K : ComplexSlots J (k+1)) :
    layerSize (layerIntegral U R w (rawRise U⁻¹ K))≤
      threeCost ν C*timeSize R w*layerSize K := by
  have q := Real.sqrt_le_sqrt (full_triple_square hν hg he hs hR hc decay hw (complexMomentumSlice K))
  rw [Real.sqrt_mul (by positivity),Real.sqrt_mul (integral_nonneg fun _ => sq_nonneg _),
    ←mul_assoc] at q
  rw [layerSize,layerSize,←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  exact q.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (slice_mass_le K))
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))

theorem rise_multiplicity (k : ℕ) : ‖((-((k:ℝ)+1):ℝ):ℂ)‖=(k:ℝ)+1 := by
  rw [Complex.norm_real,Real.norm_eq_abs,abs_neg,abs_of_nonneg (by positivity)]

theorem raised_layer_size (hR : 0<R) {C : ℝ} (hc : 0≤C)
    (decay : ∀ r ∈ Icc (0:ℝ) R,positionMaximum U U⁻¹ r≤C*(1+r)^(-((7:ℝ)/6)))
    {w : ℝ → ℂ} (hw : MemLp w 2 μ) (K : ComplexSlots J (k+1)) :
    layerSize (layerIntegral U R w (complexRaise U⁻¹ K))≤
      ((k:ℝ)+1)*(threeCost ν C*timeSize R w*layerSize K) := by
  rw [layer_raise U hw,smul_layer_size,rise_multiplicity]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (sym_layer_size _).trans ((raw_rise_size hν hg he hs hR hc decay hw _).trans
    (mul_le_mul_of_nonneg_left (sym_layer_size K)
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))))

end
end SlabHeat3D
