import SlabHeat3D.BarePhaseIntegral
import SlabHeat3D.BareReverseSigns
import SlabHeat3D.RemoveTimeDamping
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

open private shifted_power from SlabHeat3D.RemoveTimeDamping
variable {h f : Fn}

theorem bare_cos_integral (p : 0<ν) (u : Continuous (fun k : SlabWave => h (X,k)))
    (v : Continuous (fun k : SlabWave => f (X,k))) (t : ℝ) :
    bareInfiniteWork ν h f X t=(3/32:ℂ)*∑ s,∫ k,bareCosTerm ν t X h f s k ∂freeLaw := by
  let F := barePhaseTerm ν t X h f
  have e (s) : (∫ k,bareCosTerm ν t X h f s k ∂freeLaw)=
      ((∫ k,F s k ∂freeLaw)+(∫ k,F (flipSigns s) k ∂freeLaw))/2 := by
    have a (r) : Continuous (F r) := bare_phase_cont p u v t r
    have b := (a s).integrable_of_hasCompactSupport (μ:=freeLaw) (HasCompactSupport.of_compactSpace _)
    have c : Continuous (fun k => F (flipSigns s) (-k)) := (a _).comp continuous_neg
    simp_rw [bare_cos_pair]
    rw [integral_div,integral_add b (c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
      bare_free_change _ neg_neg bare_free_neg (F (flipSigns s))]
  rw [bare_phase_integral p u v]
  simp_rw [e]
  rw [←Finset.sum_div,sum_add_distrib,flipSigns.sum_comp (fun s => ∫ k,F s k ∂freeLaw)]
  unfold F
  ring

theorem bare_half_integrable (p : 0<ν) (u : Continuous (fun k : SlabWave => h (X,k)))
    (v : Continuous (fun k : SlabWave => f (X,k))) :
    IntegrableOn (bareInfiniteWork ν h f X) (Ioi 0) := by
  have a (s) : StronglyMeasurable (fun t => ∫ k,bareCosTerm ν t X h f s k ∂freeLaw) := by
    have c := wave_phase_cont ν X s
    have b := bare_amplitude_cont p u v s
    have g : Continuous (Function.uncurry (fun t k => bareCosTerm ν t X h f s k)) := by
      simp only [bareCosTerm]
      exact (Complex.continuous_ofReal.comp (Real.continuous_cos.comp
        (continuous_fst.mul (c.comp continuous_snd)))).mul (b.comp continuous_snd)
    exact g.stronglyMeasurable.integral_prod_right
  have m : StronglyMeasurable (bareInfiniteWork ν h f X) := by
    rw [show bareInfiniteWork ν h f X=fun t => (3/32:ℂ)*∑ s,∫ k,bareCosTerm ν t X h f s k ∂freeLaw
      from funext (bare_cos_integral p u v)]
    apply StronglyMeasurable.mul stronglyMeasurable_const
    simpa only [Finset.sum_apply] using (Finset.stronglyMeasurable_sum Finset.univ fun s _ => a s)
  obtain ⟨C,_,b⟩ := bare_pair_decay p
  have i := u.memLp_of_hasCompactSupport (μ:=waveLaw) (p:=2) (HasCompactSupport.of_compactSpace _)
  have j := v.memLp_of_hasCompactSupport (μ:=waveLaw) (p:=2) (HasCompactSupport.of_compactSpace _)
  have z := (((shifted_power (by norm_num : -(7:ℝ)/6 < -1)).const_mul C).mul_const
    ‖i.toLp _‖).mul_const ‖j.toLp _‖
  refine z.mono' m.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact (b t ht.le X h f i j).1

end
end SlabHeat3D
