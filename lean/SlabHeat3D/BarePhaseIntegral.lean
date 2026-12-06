import SlabHeat3D.BareSignedAverage
import SlabHeat3D.BareClosedRows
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

theorem bare_leg_cont (ν : ℝ) (u : Continuous (fun k : SlabWave => f (X,k))) (s : Bool) :
    Continuous (fun k : SlabWave => bareSignedLeg ν f (X,k) s) := by
  have c : Continuous (fun k : SlabWave => bareFrequency ν (X,k)) :=
    (dispersion_cont ν).comp (continuous_const.prodMk continuous_id)
  have a : Continuous (fun k : SlabWave => branchAmplitude f (X,k) s) := by
    cases s
    · exact u.comp continuous_neg
    · exact u
  exact (continuous_const.mul (Complex.continuous_ofReal.comp c)).mul a

theorem bare_amplitude_cont (p : 0<ν) (u : Continuous (fun k : SlabWave => h (X,k)))
    (v : Continuous (fun k : SlabWave => f (X,k))) (s : FourSigns) :
    Continuous (bareAmplitude ν X h f s) := by
  have a {g : Fn} (b : Continuous (fun k : SlabWave => g (X,k))) :
      Continuous (fun k => bareSlotSum ν X g k s) :=
    continuous_finset_sum _ fun i _ => (bare_leg_cont ν b (s i)).comp (closed_wave_cont i)
  unfold bareAmplitude
  simp only [div_eq_mul_inv]
  exact ((a u).mul (a v)).mul (inverse_denominator_cont p X)

theorem bare_phase_cont (p : 0<ν) (u : Continuous (fun k : SlabWave => h (X,k)))
    (v : Continuous (fun k : SlabWave => f (X,k))) (t : ℝ) (s : FourSigns) :
    Continuous (barePhaseTerm ν t X h f s) :=
  (Complex.continuous_exp.comp (continuous_const.mul
    (Complex.continuous_ofReal.comp (wave_phase_cont ν X s)))).mul (bare_amplitude_cont p u v s)

private theorem work_cont (p : 0<ν) (u : Continuous (fun k : SlabWave => h (X,k)))
    (v : Continuous (fun k : SlabWave => f (X,k))) (t : ℝ) (a b : Bool) :
    Continuous (fun k : SlabWave => bareWorkLine ν t h f a b (X,k)) := by
  have c : Continuous (fun k : SlabWave => bareFrequency ν (X,k)) :=
    (dispersion_cont ν).comp (continuous_const.prodMk continuous_id)
  have e : Continuous (fun k : SlabWave => bareWorkLine ν t h f a b (reverseWave (X,k))) := by
    simp_rw [bare_work_line_polar p]
    apply continuous_finset_sum
    intro s _
    have d : Continuous (fun k : SlabWave => lineWeight ν t (X,k) s) := by
      unfold lineWeight lineRate
      apply Continuous.div
      · fun_prop
      · fun_prop
      · intro k
        have z := Complex.ofReal_ne_zero.mpr (bare_frequency_pos p (X,k)).ne'
        exact mul_ne_zero (by norm_num) (pow_ne_zero _ z)
    have g := bare_leg_cont ν u s
    have l := bare_leg_cont ν v s
    cases a <;> cases b <;> simp only [if_true,Bool.false_eq_true,if_false] <;> fun_prop
  have r := e.comp continuous_neg
  change Continuous (fun k : SlabWave => bareWorkLine ν t h f a b (X,- -k)) at r
  simpa only [neg_neg] using r

theorem bare_phase_integral (p : 0<ν) (u : Continuous (fun k : SlabWave => h (X,k)))
    (v : Continuous (fun k : SlabWave => f (X,k))) (t : ℝ) :
    bareInfiniteWork ν h f X t=(3/32:ℂ)*∑ s,∫ k,barePhaseTerm ν t X h f s k ∂freeLaw := by
  have a := bare_closed_rows (work_cont p u v t)
  let g := fun k => (24/4^2:ℂ)*∑ i,∑ j,pairedProduct (bareWorkLine ν t h f) X i j k
  have e : bareInfiniteWork ν h f X t=∫ k,g k ∂freeLaw := by
    rw [bare_work_average]
    unfold g
    rw [integral_const_mul,integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => (a i j).1))]
    simp_rw [fun i => integral_finset_sum univ (fun j _ => (a i j).1),fun i j => (a i j).2]
  rw [e,←bare_free_change _ neg_neg bare_free_neg g]
  unfold g
  simp_rw [bare_signed_average p]
  rw [integral_const_mul,integral_finset_sum _ (fun s _ =>
    (bare_phase_cont p u v t s).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]

end
end SlabHeat3D
