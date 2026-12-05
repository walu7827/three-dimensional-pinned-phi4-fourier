import SlabHeat3D.FourLegFormula
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
local notation "oneSpring" => (by norm_num : (0:ℝ)≤1)

/-- Substitute (53), in its cosine form, into the fixed-time
integrand of R5 (42). No time, clock or resonance limit is taken. -/
theorem four_record_limit {ν u ℓ : ℝ} (p : 0<ν) (hu : 0≤u)
    (ε : ℕ → ℝ) (m : ℕ → ℕ) [∀ n,NeZero (m n)] (he : ∀ n,0≤ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (hm : Tendsto m atTop atTop) (l q : ℝ) :
    Integrable (fourCosIntegral ν u ℓ l q) cellLaw ∧
    ∀ η : ℝ,0<η → ∀ᶠ n in atTop,∃ hs : 3*ε n<ν^4,
      let U := hartreeEnergyRoot n (m n) p oneSpring (he n) hs
      ‖signedContraction (periodicTwoTime ν u) (nativeFace U (l*ε n^2/q))-
        (∫ X in (0:ℝ)..1,fourCosIntegral ν u ℓ l q X)‖<η := by
  obtain ⟨g,h⟩ := local_record_limit p hu ε m he scale hm l q
  have a : ∀ᵐ X ∂cellLaw,X ∈ Ioo (0:ℝ) 1 := by
    rw [cellLaw,←Measure.restrict_congr_set Ioo_ae_eq_Ico]
    exact ae_restrict_mem measurableSet_Ioo
  have e : localContraction (lineSymbol ν u) (physicalRecordSymbol ν ℓ l q)
      =ᵐ[cellLaw] fourCosIntegral ν u ℓ l q :=
    a.mono fun X hx => (four_leg_formula p u ℓ l q hx).trans (phase_eq_cos p u ℓ l q X)
  have t := integral_congr_ae e
  rw [cellLaw,integral_Ico_eq_integral_Ioc,integral_Ico_eq_integral_Ioc,
    ←intervalIntegral.integral_of_le zero_le_one,←intervalIntegral.integral_of_le zero_le_one] at t
  rw [t] at h
  exact ⟨g.congr e,h⟩

end
end SlabHeat3D
