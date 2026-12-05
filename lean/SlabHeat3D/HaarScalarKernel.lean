import SlabHeat3D.ResonanceTimeLimit
import SlabHeat3D.ScalarDecay
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000


private theorem angle_haar (f : WaveCircle → ℂ) (a b : ℝ) (e : a+2*π=b) :
    (∫ k,f k ∂waveHaar)=angleMean a b (fun t => f t) := by
  subst b
  rw [waveHaar,AddCircle.integral_haarAddCircle,←AddCircle.intervalIntegral_preimage _ a,
    angleMean,Complex.real_smul]
  push_cast
  rfl

private theorem triple_haar (f : SlabWave → ℂ) (c : Continuous f) :
    (∫ k,f k ∂waveLaw)=tripleAverage (fun z => f (z.1,z.2.1,z.2.2)) := by
  rw [waveLaw,integral_prod _ (c.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)),angle_haar _ (-π) π (by ring),tripleAverage]
  congr 1
  funext t
  have d : Continuous (fun z : WaveCircle × WaveCircle => f (t,z)) :=
    c.comp (continuous_const.prodMk continuous_id)
  rw [integral_prod_symm _ (d.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)),angle_haar _ 0 _ (zero_add _)]
  congr 1
  funext y
  exact angle_haar _ 0 _ (zero_add _)

private theorem char_angle (n : ℤ) (x : ℝ) :
    fourier n (x:WaveCircle)=harmonic n x := by
  rw [fourier_coe_apply,harmonic]
  congr 1
  push_cast
  have p : (π:ℂ)≠0 := by exact_mod_cast Real.pi_ne_zero
  field_simp

def legPhase (ν u : ℝ) (s : Bool) (k : SlabWave) :=
  Complex.exp (((waveSign s*bareFrequency ν (0,k)*u:ℝ):ℂ)*Complex.I)

theorem leg_phase_cont (ν u : ℝ) (s : Bool) : Continuous (legPhase ν u s) := by
  unfold legPhase
  have c := dispersion_cont ν
  fun_prop

theorem leg_phase_unit (ν u : ℝ) (s : Bool) (k : SlabWave) :
    ‖legPhase ν u s k‖=1 := Complex.norm_exp_ofReal_mul_I _

/-- R4 (35) uses exactly the normalized three-circle coefficient needed in R6. -/
theorem leg_scalar_kernel (ν u : ℝ) (s : Bool) (h : RelativeStep) :
    (∫ k,legPhase ν u s k*stepWave h k ∂waveLaw)=scalarKernel (ν^2) (waveSign s) u h := by
  have c := leg_phase_cont ν u s
  rw [triple_haar (fun k => legPhase ν u s k*stepWave h k) (by unfold stepWave; fun_prop),scalarKernel]
  congr 1
  funext z
  have e (x : ℝ) : (harmonic 1 x).re=Real.cos x := by
    simp [harmonic,Complex.exp_ofReal_mul_I_re]
  simp only [stepWave,char_angle,legPhase,bareFrequency,limitingNormalMass,e,
    character3,latticePhase,latticeEnergy]
  ring_nf

end
end SlabHeat3D
