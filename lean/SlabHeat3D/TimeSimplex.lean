import SlabHeat3D.TimeVolterra
namespace SlabHeat3D
open MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal Matrix SchwartzMap InnerProductSpace ComplexConjugate Interval ContDiff
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1200000
local notation "W(" x ")" => Measure.restrict (volume : Measure ℝ) (Ioc 0 x)
local notation "H" => Lp ℂ 2 (cellLaw.prod waveLaw)
variable {ν ℓ T : ℝ}

/-- The first lag consumes w units of the remaining simplex. Beyond r the
translated vector vanishes. The order of spatial operators is unchanged. -/
private theorem ordered_lag_bound (p : 0<ν) (ℓ : ℝ) (s : Bool) (j : ℕ)
    {r : ℝ} (hr : 0≤r) (ht : r≤T) (f : ParityTimeSpace T) (h : LagRoom s r f) :
    ‖(timeVolterra p ℓ T s ^ j) f‖ ≤
      (r*‖jointCollision p‖)^j / (j.factorial:ℝ) * ‖f‖ := by
  induction j generalizing r f with
  | zero => simp
  | succ j ih =>
    let L := timeVolterra p ℓ T s ^ j
    have sub : Ioc 0 r ⊆ Ioc 0 T := Ioc_subset_Ioc le_rfl ht
    have k : timeVolterra p ℓ T s f=∫ w in Ioc 0 r,lagSection p ℓ s f w := by
      have e : ∀ᵐ w ∂W(T), w ∉ Ioc 0 r → lagSection p ℓ s f w=0 := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with w hw hn
        exact lag_room_empty (lag_room_step p ℓ h w)
          (sub_nonpos.mpr (le_of_not_ge (fun a => hn ⟨hw.1,a⟩)))
      have a := setIntegral_eq_integral_of_ae_compl_eq_zero e
      rw [Measure.restrict_restrict_of_subset sub] at a
      exact a.symm
    have i : Integrable (lagSection p ℓ s f) W(r) :=
      (lag_section_integrable p ℓ s f).mono_measure (Measure.restrict_mono sub le_rfl)
    have e := congrArg (fun A : ParityTimeSpace T →L[ℂ] ParityTimeSpace T => A f)
      (pow_succ (timeVolterra p ℓ T s) j)
    have b := (congrArg L k).trans (L.integral_comp_comm i).symm
    refine (congrArg norm (e.trans b)).trans_le (le_trans ?_
      (le_of_eq (ordered_lag_integral hr ‖jointCollision p‖ ‖f‖ j)))
    have c : Continuous (fun w => ((r-w)*‖jointCollision p‖)^j /
        (j.factorial:ℝ) * (‖jointCollision p‖*‖f‖)) := by fun_prop
    apply norm_integral_le_of_norm_le c.integrableOn_Ioc
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with w hw
    have u := sub_nonneg.mpr hw.2
    exact (ih u ((sub_le_self r hw.1.le).trans ht) _ (lag_room_step p ℓ h w)).trans
      (mul_le_mul_of_nonneg_left (lag_section_bound p ℓ s f w) (by positivity))

theorem time_volterra_power (p : 0<ν) (ℓ : ℝ) (ht : 0≤T) (s : Bool) (j : ℕ) :
    ‖timeVolterra p ℓ T s ^ j‖ ≤ (T*‖jointCollision p‖)^j / (j.factorial:ℝ) :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    (fun f => ordered_lag_bound p ℓ s j ht le_rfl f (lag_room_full s f))

end
end SlabHeat3D
