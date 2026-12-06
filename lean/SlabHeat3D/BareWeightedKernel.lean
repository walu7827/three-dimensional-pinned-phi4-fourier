import SlabHeat3D.BareEnergyStrip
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

open private triple_haar char_angle from SlabHeat3D.HaarScalarKernel

def bareWeightedLeg (ν t : ℝ) (s : Bool) (k : SlabWave) :=
  legPhase ν t s k*((bareFrequency ν (0,k):ℂ)^2)⁻¹

theorem bare_weighted_cont (hν : 0<ν) (t : ℝ) (s : Bool) :
    Continuous (bareWeightedLeg ν t s) := by
  have c := (dispersion_cont ν).comp (continuous_const (y:=(0:ℝ)) |>.prodMk
    (continuous_id (X:=SlabWave)))
  exact (leg_phase_cont ν t s).mul (((Complex.continuous_ofReal.comp c).pow 2).inv₀ fun k =>
    pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (bare_frequency_pos hν _).ne'))

private theorem weighted_haar (hν : 0<ν) (t : ℝ) (s : Bool) (h : RelativeStep) :
    (∫ k,bareWeightedLeg ν t s k*conj (stepWave h k) ∂waveLaw)=
    tripleAverage (fun z => character3 (-h) z*latticePhase (ν^2) (waveSign s) t z*
      realTrace (bareEnergyAmplitude ν) z) := by
  have c := bare_weighted_cont hν t s
  rw [triple_haar (fun k => bareWeightedLeg ν t s k*conj (stepWave h k))
    (by unfold stepWave; fun_prop)]
  congr 1
  funext z
  have e (x : ℝ) : (harmonic 1 x).re=Real.cos x := by
    simp [harmonic,Complex.exp_ofReal_mul_I_re]
  simp only [bareWeightedLeg,←Complex.ofReal_pow,bare_frequency_square hν,stepWave,map_mul,←fourier_neg]
  simp only [Prod.fst_neg,Prod.snd_neg,char_angle,legPhase,bareFrequency,limitingNormalMass,e,
    character3,latticePhase,latticeEnergy,realTrace,bareEnergyAmplitude,angleEnergy]
  push_cast
  ring_nf

theorem bare_weighted_decay (hν : 0<ν) :
    ∃ C : ℝ,0<C ∧ ∀ t : ℝ,0≤t → ∀ s h,dispersionWeight t*
      ‖∫ k,bareWeightedLeg ν t s k*conj (stepWave h k) ∂waveLaw‖≤C := by
  obtain ⟨r,rp,b⟩ := bare_energy_strip hν
  obtain ⟨C,p,a⟩ := Dispersion.strip_amplitude_decay (b:=ν^2) (sq_pos_of_pos hν)
  have u := spectral_mass_pos r
  refine ⟨r⁻¹*spectralMass r^3*C,by positivity,fun t ht s h => ?_⟩
  rw [weighted_haar hν]
  exact a (ν^2) ⟨le_rfl,le_rfl⟩ t ht s (-h) r r⁻¹ rp (by positivity) _ b

end
end SlabHeat3D
