import SlabHeat3D.UnbalancedPhase
import SlabHeat3D.PositiveResonance
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

theorem unbalanced_limit {ν : ℝ} (p : 0<ν) (ℓ l q : ℝ) {s : FourSigns} (h : s ∉ twoPairs) :
    Tendsto (fun η => broadenedTerm ν ℓ l q η s) (𝓝[>] 0) (𝓝 0) := by
  have n := unbalanced_phase_ne p h
  have c : Continuous (fun k => ((wavePhase ν 0 k s)^2)⁻¹) :=
    ((wave_phase_cont ν 0 s).pow 2).inv₀ (fun k => pow_ne_zero _ (n k))
  obtain ⟨B,b⟩ := isCompact_univ.exists_bound_of_continuousOn c.continuousOn
  obtain ⟨K,d⟩ := joint_amplitude_bound p
  have v : Tendsto (fun η : ℝ => η*B*K) (𝓝[>] 0) (𝓝 0) := by
    simpa using (((continuous_id.mul continuous_const).mul continuous_const :
      Continuous (fun η : ℝ => η*B*K)).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ)))
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ v
  filter_upwards [self_mem_nhdsWithin] with η hη
  have a : 0<η := hη
  unfold broadenedTerm
  have e (z : PositionWaves) :
      ‖(resonanceKernel η (jointPhase ν s z):ℂ)*jointAmplitude ν ℓ l q s z‖≤η*B*K := by
    have g := b z.2 trivial
    have t : (jointPhase ν s z)^2>0 := sq_pos_of_ne_zero (n z.2)
    have r : resonanceKernel η (jointPhase ν s z)≤η*B := by
      rw [resonanceKernel,div_eq_mul_inv]
      apply mul_le_mul_of_nonneg_left _ a.le
      exact (inv_anti₀ t (le_add_of_nonneg_left (sq_nonneg η))).trans ((le_abs_self _).trans g)
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (show 0≤resonanceKernel η (jointPhase ν s z)
      by unfold resonanceKernel; positivity)]
    exact mul_le_mul r (d ℓ l q s z) (norm_nonneg _)
      ((show 0≤resonanceKernel η (jointPhase ν s z) by unfold resonanceKernel; positivity).trans r)
  simpa using norm_integral_le_of_norm_le_const (μ:=positionWaveLaw) (Eventually.of_forall e)

theorem two_pair_limit {ν ℓ : ℝ} (p : 0<ν) (h : 0≤ℓ) (l q : ℝ) :
    Tendsto (fun η => (-3/32:ℂ)*∑ s ∈ twoPairs,broadenedTerm ν ℓ l q η s) (𝓝[>] 0)
      (𝓝 (∫ u in Ioi (0:ℝ),averagedFour ν ℓ l q u)) := by
  have t : Tendsto (fun η => ∑ s ∈ twoPairsᶜ,broadenedTerm ν ℓ l q η s) (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_finset_sum twoPairsᶜ
      (fun s hs => unbalanced_limit p ℓ l q (mem_compl.mp hs))
  have e := (broadened_time_limit p h l q).sub (t.const_mul (-3/32:ℂ))
  simp only [mul_zero,sub_zero] at e
  apply e.congr
  intro η
  rw [←sum_add_sum_compl twoPairs,mul_add,add_sub_cancel_right]

end
end SlabHeat3D
