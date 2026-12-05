import SlabHeat3D.ExitIntegral
import SlabHeat3D.CellHitSeries
import SlabHeat3D.ExitMeasurable
namespace SlabHeat3D
open MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal Matrix SchwartzMap InnerProductSpace ComplexConjugate Interval ContDiff
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1200000
local notation "W(" x ")" => Measure.restrict (volume : Measure ℝ) (Ioc 0 x)
local notation "ρ" => Measure.prod cellLaw waveLaw
local notation "H" => Lp ℂ 2 (cellLaw.prod waveLaw)
variable {ν ℓ T : ℝ}

theorem cell_hit_integrals (p : 0<ν) (ℓ T : ℝ) {f : PacketPoint → ℂ}
    (m : Measurable f) (i : Integrable f ρ) :
    (∀ j,Integrable (cellHit ν ℓ T j f) ρ) ∧
    Summable (fun j => ∫ x,‖cellHit ν ℓ T j f x‖ ∂ρ) ∧
    (∑' j,∫ x,‖cellHit ν ℓ T j f x‖ ∂ρ)≤(1/2)*(∫ x,‖f x‖ ∂ρ) := by
  have e := cell_hit_sum p ℓ T f
  have b := i.norm.const_mul (1/2:ℝ)
  have a (j : ℕ) : Integrable (cellHit ν ℓ T j f) ρ := by
    apply b.mono' (cell_hit_meas ν ℓ T j m).aestronglyMeasurable
    filter_upwards [e] with x h
    exact (Finset.single_le_sum (f:=fun n => ‖cellHit ν ℓ T n f x‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_self j))).trans (h.2 _)
  have t (N : ℕ) : (∑ j ∈ Finset.range N,∫ x,‖cellHit ν ℓ T j f x‖ ∂ρ)≤
      (1/2)*(∫ x,‖f x‖ ∂ρ) := by
    rw [←integral_finset_sum _ (fun j _ => (a j).norm),←integral_const_mul]
    exact integral_mono_ae (integrable_finset_sum _ (fun j _ => (a j).norm)) b
      (e.mono fun _ h => h.2 N)
  have s := summable_of_sum_range_le (fun _ => integral_nonneg fun _ => norm_nonneg _) t
  exact ⟨a,s,le_of_tendsto s.hasSum.tendsto_sum_nat (Eventually.of_forall t)⟩

theorem exit_leg_integrals (p : 0<ν) (hl : 0<ℓ) (T : ℝ) (j : ℕ)
    {f : PacketPoint → ℂ} (m : Measurable f) (i : Integrable f ρ) :
    IntegrableOn (exitFlux ν ℓ f) (exitLeg ν ℓ j) (Measure.prod W(T) waveLaw) ∧
    (∫ q in exitLeg ν ℓ j,exitFlux ν ℓ f q ∂Measure.prod W(T) waveLaw)=
      ℓ • ∫ x,cellHit ν ℓ T j f x ∂ρ ∧
    (∫ q in exitLeg ν ℓ j,‖exitFlux ν ℓ f q‖ ∂Measure.prod W(T) waveLaw)=
      ℓ*(∫ x,‖cellHit ν ℓ T j f x‖ ∂ρ) := by
  have s := exit_leg_meas ν ℓ j
  have a := exit_integral_change p hl j ((exit_flux_meas ν ℓ m).indicator s).stronglyMeasurable
    ((cell_hit_integrals p ℓ T m i).1 j) (exit_flux_leg_change p hl T j f)
  simpa only [integrable_indicator_iff s,norm_indicator_eq_indicator_norm,integral_indicator s] using a

end
end SlabHeat3D
