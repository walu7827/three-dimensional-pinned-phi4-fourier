import SlabHeat3D.BareWidths
import SlabHeat3D.BareCosIntegral
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate Matrix
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000

open Fin.CommRing Matrix ProbabilityTheory
variable {n M : ℕ} [NeZero M] {m : ℕ → ℕ} [∀ n,NeZero (m n)]
variable {ν X L : ℝ}
local notation "I" => Site n M
local notation "V" => slabVolume n M
local notation "Fn" => PacketPoint → ℂ
local notation "Side" => PacketPoint → Bool → ℂ

variable {h f : Fn}

theorem bare_damped_limit (p : 0<ν) (u : Continuous (fun k : SlabWave => h (X,k)))
    (v : Continuous (fun k : SlabWave => f (X,k))) :
    Tendsto (fun η => (3/32:ℂ)*∑ s,bareWidth ν X h f η s) (𝓝[>] 0)
      (𝓝 (∫ t in Ioi (0:ℝ),bareInfiniteWork ν h f X t)) := by
  apply (remove_time_damping (bare_half_integrable p u v)).congr'
  filter_upwards [self_mem_nhdsWithin] with η hη
  have i (s) := (bare_amplitude_cont p u v s).integrable_of_hasCompactSupport (μ:=freeLaw)
    (HasCompactSupport.of_compactSpace _)
  simp_rw [bare_cos_integral p u v,mul_left_comm (Complex.ofReal _) (3/32:ℂ),Finset.mul_sum _ _ (Complex.ofReal _)]
  simp only [bareCosTerm]
  rw [integral_const_mul,integral_finset_sum _ (fun s _ => damped_average_integrable (i s)
    (wave_phase_cont ν X s) hη)]
  exact congrArg ((3/32:ℂ)*·) (sum_congr rfl fun s _ =>
    damped_average_eq (i s) (wave_phase_cont ν X s) hη)

theorem bare_unbalanced_limit (p : 0<ν) (u : Continuous (fun k : SlabWave => h (X,k)))
    (v : Continuous (fun k : SlabWave => f (X,k))) {s : FourSigns} (hs : s ∉ twoPairs) :
    Tendsto (fun η => bareWidth ν X h f η s) (𝓝[>] 0) (𝓝 0) := by
  have n (k) : wavePhase ν X k s≠0 := unbalanced_phase_ne p hs k
  have c := ((wave_phase_cont ν X s).pow 2).inv₀ (fun k => pow_ne_zero _ (n k))
  obtain ⟨B,b⟩ := isCompact_univ.exists_bound_of_continuousOn c.continuousOn
  obtain ⟨K,d⟩ := isCompact_univ.exists_bound_of_continuousOn (bare_amplitude_cont p u v s).continuousOn
  have z : Tendsto (fun η : ℝ => η*B*K) (𝓝[>] 0) (𝓝 0) := by
    simpa using (((continuous_id.mul continuous_const).mul continuous_const :
      Continuous (fun η : ℝ => η*B*K)).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ)))
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ z
  filter_upwards [self_mem_nhdsWithin] with η hη
  have a : 0<η := hη
  have e (k) : ‖(resonanceKernel η (wavePhase ν X k s):ℂ)*bareAmplitude ν X h f s k‖≤η*B*K := by
    have t := sq_pos_of_ne_zero (n k)
    have r : resonanceKernel η (wavePhase ν X k s)≤η*B := by
      rw [resonanceKernel,div_eq_mul_inv]
      apply mul_le_mul_of_nonneg_left _ a.le
      exact (inv_anti₀ t (le_add_of_nonneg_left (sq_nonneg η))).trans ((le_abs_self _).trans (b k trivial))
    have y : 0≤resonanceKernel η (wavePhase ν X k s) := by unfold resonanceKernel; positivity
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg y]
    exact mul_le_mul r (d k trivial) (norm_nonneg _) (y.trans r)
  simpa [bareWidth] using norm_integral_le_of_norm_le_const (μ:=freeLaw) (Eventually.of_forall e)

theorem bare_two_pair_limit (p : 0<ν) (u : Continuous (fun k : SlabWave => h (X,k)))
    (v : Continuous (fun k : SlabWave => f (X,k))) :
    Tendsto (fun η => (3/32:ℂ)*∑ s ∈ twoPairs,bareWidth ν X h f η s) (𝓝[>] 0)
      (𝓝 (∫ t in Ioi (0:ℝ),bareInfiniteWork ν h f X t)) := by
  have a : Tendsto (fun η => ∑ s ∈ twoPairsᶜ,bareWidth ν X h f η s) (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_finset_sum twoPairsᶜ
      (fun s hs => bare_unbalanced_limit p u v (Finset.mem_compl.mp hs))
  have e := (bare_damped_limit p u v).sub (a.const_mul (3/32:ℂ))
  simp only [mul_zero,sub_zero] at e
  apply e.congr
  intro η
  rw [←sum_add_sum_compl twoPairs,mul_add,add_sub_cancel_right]

end
end SlabHeat3D
