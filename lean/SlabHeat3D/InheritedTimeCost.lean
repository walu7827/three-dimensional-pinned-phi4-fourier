import SlabHeat3D.InheritedSignal
namespace SlabHeat3D
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false

open scoped Matrix
variable {n M k d l : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)

local notation "Mat" => Matrix (Site n M) (Site n M) ℝ
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg he hs
open Set
variable {R : ℝ}
local notation "μ" => volume.restrict (Icc (0:ℝ) R)
local notation "V" => slabVolume n M

/-- R20 (177), R21 (183), both old marks. The coefficient on the
right uses the previous layer only over its available time window. -/
theorem inherited_time_square (hR : 0<R) {C D H h : ℝ} (hc : 0≤C)
    (decay : ∀ t ∈ Icc (0:ℝ) R,positionMaximum U U⁻¹ t≤C*(1+t)^(-((7:ℝ)/6)))
    {w : ℝ → ℂ} (hw : MemLp w 2 μ) (hp : 0≤h) (hr : h≤D-R)
    (e : MarkLayout k d) (c : Fin 2 → Bool) (K : ComplexSlots J (k+1))
    (prev : ∀ u ∈ Icc (0:ℝ) D,pairAtTime U u K≤H) :
    cMass (timedRead U h (skipMark (skipMark (skipMark e))) c
      (layerIntegral U R w (rawRise U⁻¹ K)))/V≤
      12*(C*(1/ν^2)^2)*(∫ t,‖w t‖^2 ∂μ)*H^2 := by
  have hv : 0<V := slab_volume_pos
  have b := inherited_signal_mem U hw h e c K
  have g := three_free_bound hν hg he hs hR hc decay b
  have wi := (memLp_two_iff_integrable_sq_norm hw.aestronglyMeasurable).mp hw
  have bound : (∫ t,∑ z,cMass (fun i => inheritedSignal U w h e c K z i t) ∂μ)≤
      (∫ t,‖w t‖^2 ∂μ)*(H^2*V) := by
    rw [←integral_mul_const]
    apply integral_mono_ae (integrable_finset_sum _ (fun z _ => signal_energy_integrable b z))
      (wi.mul_const _)
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [inherited_signal_mass]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ hv).mp
      (inherited_window hν hg he hs ht.1 ht.2 hp hr e c K prev)) (sq_nonneg _)
  rw [inherited_integral_identity U hw,div_le_iff₀ hv]
  exact g.trans ((mul_le_mul_of_nonneg_left bound (by positivity)).trans_eq (by ring))

theorem window_weight_cost (hR : 0<R) {w : ℝ → ℂ} (hw : MemLp w 2 μ)
    (unit : ∀ᵐ t ∂μ,‖w t‖≤1) : (∫ t,‖w t‖^2 ∂μ)≤R := by
  have wi := (memLp_two_iff_integrable_sq_norm hw.aestronglyMeasurable).mp hw
  have g : (∫ t,‖w t‖^2 ∂μ)≤∫ _t,(1:ℝ) ∂μ := by
    apply integral_mono_ae wi (integrable_const _)
    filter_upwards [unit] with t ht
    exact pow_le_one₀ (norm_nonneg _) ht
  rw [integral_const,smul_eq_mul,mul_one,Measure.real,Measure.restrict_apply_univ,
    ←Measure.real,Real.volume_real_Icc,sub_zero,max_eq_left hR.le] at g
  exact g

theorem inherited_sqrt_time (hR : 0<R) {C D H h : ℝ} (hc : 0≤C)
    (decay : ∀ t ∈ Icc (0:ℝ) R,positionMaximum U U⁻¹ t≤C*(1+t)^(-((7:ℝ)/6)))
    {w : ℝ → ℂ} (hw : MemLp w 2 μ) (unit : ∀ᵐ t ∂μ,‖w t‖≤1)
    (hp : 0≤h) (hr : h≤D-R)
    (e : MarkLayout k d) (c : Fin 2 → Bool) (K : ComplexSlots J (k+1))
    (prev : ∀ u ∈ Icc (0:ℝ) D,pairAtTime U u K≤H) :
    cLength (timedRead U h (skipMark (skipMark (skipMark e))) c
      (layerIntegral U R w (rawRise U⁻¹ K)))/Real.sqrt V≤
      Real.sqrt (12*(C*(1/ν^2)^2))*Real.sqrt R*H := by
  have hp' := (pair_at_time_nonneg U 0 K).trans (prev 0 ⟨le_rfl,by linarith⟩)
  have g := inherited_time_square hν hg he hs hR hc decay hw hp hr e c K prev
  have p := g.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (window_weight_cost hR hw unit) (by positivity)) (sq_nonneg _))
  have a := Real.sqrt_le_sqrt p
  rw [Real.sqrt_div (c_mass_nonneg _),Real.sqrt_mul (by positivity),Real.sqrt_sq hp',
    Real.sqrt_mul (by positivity)] at a
  exact a
end
end SlabHeat3D
