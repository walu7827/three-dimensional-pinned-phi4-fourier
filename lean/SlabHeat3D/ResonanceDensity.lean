import SlabHeat3D.ResonanceTimeLimit
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000


theorem phase_four (ν : ℝ) (k : FreeWaves) :
    collisionPhase ν k=bareFrequency ν (0,k.1)+bareFrequency ν (0,k.2.1)-
      bareFrequency ν (0,k.2.2)-bareFrequency ν (0,k.1+k.2.1-k.2.2) := by
  simp [collisionPhase,Fin.sum_univ_four,collisionSigns,collisionWaves,waveSign,sub_eq_add_neg]

theorem phase_four_cont (ν : ℝ) : Continuous (collisionPhase ν) := by
  rw [funext (phase_four ν)]
  have c : Continuous (fun k : SlabWave => bareFrequency ν (0,k)) :=
    (dispersion_cont ν).comp (continuous_const.prodMk continuous_id)
  exact (((c.comp continuous_fst).add (c.comp continuous_snd.fst)).sub
    (c.comp continuous_snd.snd)).sub
      (c.comp ((continuous_fst.add continuous_snd.fst).sub continuous_snd.snd))

theorem resonance_density_cont (ν : ℝ) {η : ℝ} (p : 0<η) :
    Continuous (fun k => poissonWidth η (collisionPhase ν k)) := by
  have c := phase_four_cont ν
  unfold poissonWidth
  exact continuous_const.div (by fun_prop) (fun _ => by positivity)

theorem resonance_density_nonneg (ν : ℝ) {η : ℝ} (p : 0<η) (k : FreeWaves) :
    0≤poissonWidth η (collisionPhase ν k) := by unfold poissonWidth; positivity

/-- Positive measure before inserting the two amplitudes of (53). -/
def resonanceMeasure (ν η : ℝ) :=
  freeLaw.withDensity (fun k => ENNReal.ofReal (poissonWidth η (collisionPhase ν k)))

theorem collision_leg_cont (i : Fin 4) : Continuous (fun k => collisionWaves k i) := by
  fin_cases i
  · exact continuous_fst
  · exact continuous_snd.fst
  · exact continuous_snd.snd
  · exact (continuous_fst.add continuous_snd.fst).sub continuous_snd.snd

end
end SlabHeat3D
