import SlabHeat3D.NewTripleLength
import SlabHeat3D.MarkIntegral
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

/-- Absolute time integration in the new-leg case of (177).
Keeping the weighted integral gives the first-layer A of (183). -/
theorem fresh_time_cost {D C h : ℝ} (hp : 0≤h) (hr : h≤D-R) (hc : 0<C)
    (decay : ∀ r ∈ Icc (0:ℝ) D,positionMaximum U U⁻¹ r≤C*(1+r)^(-((7:ℝ)/6)))
    {w : ℝ → ℂ} (hw : MemLp w 2 μ)
    (T : I → ComplexSlots J k) (e : MarkLayout (k+3) (k+1)) (hit : touchesNew e)
    (c : Fin 2 → Bool) :
    cLength (timedRead U h e c (layerIntegral U R w (newTriple U T)))/Real.sqrt V≤
      freshCost ν g C*markIntegral R w*(Real.sqrt (∑ i,cMass (T i))/Real.sqrt V) := by
  let X := newTriple U T
  let f := fun t z => w t*timedRead U h e c (propagateSlots U t X) z
  have fi (z) : Integrable (fun t => f t z) μ :=
    (weighted_cont_mem hw (propagated_read_cont U h e c X z)).integrable (by norm_num)
  let L := freshCost ν g C*Real.sqrt (∑ i,cMass (T i))
  have g : ∀ᵐ t ∂μ,cLength (f t)≤‖w t‖*markDecay t*L := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [show f t=fun z => w t*timedRead U h e c (propagateSlots U t X) z from rfl,
      length_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (new_triple_length hν hg he hs ht.1 (hp:=hp)
      (by linarith [ht.2] : t+h≤D) hc decay T e hit c) (norm_nonneg _)
  have b := length_integral_le fi ((mark_integrable hw).mul_const L) g
  rw [integral_mul_const] at b
  change cLength (timedRead U h e c (layerIntegral U R w X))/Real.sqrt V≤_
  rw [show timedRead U h e c (layerIntegral U R w X)=fun z => ∫ t,f t z ∂μ from
    funext (layer_read U hw X h e c),←mul_div_assoc]
  exact div_le_div_of_nonneg_right (b.trans_eq (by unfold L markIntegral; ring)) (Real.sqrt_nonneg _)

theorem slice_mass_le (K : ComplexSlots J (k+1)) :
    (∑ i,cMass (complexMomentumSlice K i))≤cMass K := by
  unfold cMass
  rw [sum_slot_head (fun v => ‖K v‖^2)]
  rw [Fintype.sum_sum_type]
  exact le_add_of_nonneg_left (by positivity)

theorem fresh_rise_time {D C h : ℝ} (hp : 0≤h) (hr : h≤D-R) (hc : 0<C)
    (decay : ∀ r ∈ Icc (0:ℝ) D,positionMaximum U U⁻¹ r≤C*(1+r)^(-((7:ℝ)/6)))
    {w : ℝ → ℂ} (hw : MemLp w 2 μ)
    (K : ComplexSlots J (k+1)) (e : MarkLayout (k+3) (k+1)) (hit : touchesNew e)
    (c : Fin 2 → Bool) :
    cLength (timedRead U h e c (layerIntegral U R w (rawRise U⁻¹ K)))/Real.sqrt V≤
      freshCost ν g C*markIntegral R w*(cLength K/Real.sqrt V) := by
  apply (fresh_time_cost hν hg he hs hp hr hc decay hw (complexMomentumSlice K) e hit c).trans
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (Real.sqrt_le_sqrt (slice_mass_le K)) (Real.sqrt_nonneg _))
    (mul_nonneg (fresh_cost_pos hg hc).le (mark_integral_nonneg _ _))

end
end SlabHeat3D
