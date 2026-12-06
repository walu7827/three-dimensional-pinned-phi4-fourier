import SlabHeat3D.Read193Layout
import SlabHeat3D.Read193Old
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter
open scoped Matrix Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {n M k d l : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "V" => slabVolume n M
local notation "Mat" => Matrix (Site n M) (Site n M) ℝ
local notation "Sh" => Fin 2 → Equiv.Perm (Site n M)
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg he hs
variable {R : ℝ}
local notation "μ" => volume.restrict (Icc (0:ℝ) R)

theorem size193_cont (σ : Sh) (B : Mat) (e : MarkLayout k d)
    (c : Fin 2 → Bool) (x : ComplexSlots J k) :
    Continuous (fun h => size193 σ B h e c x) := by
  have a := coefficient_cont B
  unfold size193 cLength cMass read193 readWeight193 readingRowAt
  fun_prop

/-- Both marks are old. Keep their delayed norm under the time integral
in the three-free-leg estimate (167), as required by R22 (193). -/
theorem old193 (σ : Sh) (hr : 0<R) {C h : ℝ} (hc : 0≤C)
    (decay : ∀ t ∈ Icc (0:ℝ) R,positionMaximum U U⁻¹ t≤C*(1+t)^(-((7:ℝ)/6)))
    {w : ℝ → ℂ} (hw : MemLp w 2 μ) (unit : ∀ᵐ t ∂μ,‖w t‖≤1)
    (e : MarkLayout k d) (c : Fin 2 → Bool) (x : ComplexSlots J (k+1)) :
    size193 σ U h (skipMark (skipMark (skipMark e))) c
      (layerIntegral U R w (rawRise U⁻¹ x))≤
      threeCost ν C*Real.sqrt (∫ t,size193 σ U (t+h) (skipMark e) c x ^ 2 ∂μ) := by
  have hv : 0<V := slab_volume_pos
  let f := fun t => size193 σ U (t+h) (skipMark e) c x
  have cf : Continuous f :=
    (size193_cont σ U (skipMark e) c x).comp (continuous_id.add continuous_const)
  have b := inherited_signal_mem193 σ U hw h e c x
  have g₁ := three_free_bound hν hg he hs hr hc decay b
  have bound : (∫ t,∑ z,cMass (fun i => inheritedSignal193 σ U w h e c x z i t) ∂μ)≤
      (∫ t,f t^2 ∂μ)*V := by
    rw [←integral_mul_const]
    apply integral_mono_ae (integrable_finset_sum _ (fun z _ => signal_energy_integrable b z))
      (((cf.pow 2).continuousOn.integrableOn_compact isCompact_Icc).mul_const _)
    filter_upwards [unit,ae_restrict_mem measurableSet_Icc] with t u ht
    rw [inherited_signal_mass193]
    refine (mul_le_of_le_one_left ?_ (pow_le_one₀ (norm_nonneg _) u)).trans ?_
    · exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => c_mass_nonneg _
    unfold f size193
    rw [div_pow,Real.sq_sqrt hv.le,div_mul_cancel₀ _ hv.ne',c_length_sq]
    exact inherited_mass193 hν hg he hs σ ht.1 h e c x
  have cp : 0≤12*(C*(1/ν^2)^2) := by positivity
  have z := g₁.trans (mul_le_mul_of_nonneg_left bound cp)
  unfold size193 cLength
  rw [inherited_integral_identity193 σ U hw,div_le_iff₀ (Real.sqrt_pos.mpr hv)]
  refine (Real.sqrt_le_sqrt z).trans_eq ?_
  rw [←mul_assoc,Real.sqrt_mul (mul_nonneg cp (integral_nonneg fun _ => sq_nonneg _)),
    Real.sqrt_mul cp]
  rfl

end
end SlabHeat3D.EulerSum
