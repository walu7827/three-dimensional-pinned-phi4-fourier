import SlabHeat3D.FlightTaylor
namespace SlabHeat3D
open Finset MeasureTheory Set Filter
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff Real Topology NNReal ENNReal ComplexConjugate SchwartzMap FourierTransform Matrix
variable {n M : ℕ} [NeZero M]
local notation "N" => Fin (n+1)
local notation "I" => Complex.I

/-- Parameters in R6 (47), in order: the actual normal mass parameter,
the inverse packet width and microscopic time divided by width squared. -/
abbrev FlightScale := ℝ × ℝ × ℝ

def scaleAngle (k : ℝ) (v : FlightScale) (u : ℝ) := k+2*π*u*v.2.1

/-- Multiply by the last scale parameter to get the signed Taylor phase. -/
def phaseShape (s : Bool) (k : ℝ) (v : FlightScale) (u : ℝ) :=
  -waveSign s*((2*π*u)^2*bandRemainder v.1 k (scaleAngle k v u))

def movingAmplitude (g : 𝓢(ℝ,ℂ)) (s : Bool) (k : ℝ) (j l : ℕ)
    (v : FlightScale) (u : ℝ) :=
  (𝓕 g) u / ((Real.sqrt 2:ℂ)*bandFrequency v.1 (scaleAngle k v u)) *
    wallAmplitude v.1 s (firstWall s k) (scaleAngle k v u)^j *
    flightRate v.1 s (scaleAngle k v u)^l * flightChar (v.2.2*phaseShape s k v u)

theorem phase_shape_smooth (s : Bool) (k : ℝ) {v : FlightScale} (hv : 0<v.1) (u : ℝ) :
    ContDiffAt ℝ ∞ (Function.uncurry (phaseShape s k)) (v,u) := by
  have a : ContDiffAt ℝ ∞ (fun x : FlightScale × ℝ => scaleAngle k x.1 x.2) (v,u) := by
    unfold scaleAngle
    fun_prop
  exact contDiffAt_const.mul ((by fun_prop :
    ContDiffAt ℝ ∞ (fun x : FlightScale × ℝ => (2*π*x.2)^2) (v,u)).mul
      (remainder_smooth_at contDiffAt_fst.fst a hv k))

theorem moving_amplitude_smooth (g : 𝓢(ℝ,ℂ)) (s : Bool) (k : ℝ) (j l : ℕ)
    {v : FlightScale} (hv : 0<v.1) (u : ℝ) :
    ContDiffAt ℝ ∞ (Function.uncurry (movingAmplitude g s k j l)) (v,u) := by
  let h := fun x : FlightScale × ℝ => scaleAngle k x.1 x.2
  have a : ContDiffAt ℝ ∞ h (v,u) := by unfold h scaleAngle; fun_prop
  have b := band_smooth_at contDiffAt_fst.fst a hv
  have c : ContDiffAt ℝ ∞ (fun x => (bandFrequency x.1.1 (h x):ℂ)) (v,u) :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp _ b
  have r : ContDiffAt ℝ ∞ (fun x => flightRate x.1.1 s (h x)) (v,u) := by
    simp only [flightRate,Complex.ofReal_mul]
    exact (contDiffAt_const.mul c).neg.mul contDiffAt_const
  have char : ContDiff ℝ ∞ flightChar :=
    (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp
  have w (o : Bool) : ContDiffAt ℝ ∞ (fun x => wallFactor x.1.1 s o (h x)) (v,u) :=
    ((char.contDiffAt.comp _ (contDiffAt_const.mul a)).sub contDiffAt_const).add r
  have z : (Real.sqrt 2:ℂ)*bandFrequency v.1 (h (v,u))≠0 :=
    mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr (band_frequency_pos hv _).ne')
  have f : ContDiffAt ℝ ∞ (fun x : FlightScale × ℝ => (𝓕 g) x.2) (v,u) :=
    ((𝓕 g).smooth ⊤).contDiffAt.comp _ contDiffAt_snd
  have q := (w (firstWall s k)).neg.mul ((w (!(firstWall s k))).inv
    (wall_factor_ne hv s (!(firstWall s k)) (h (v,u))))
  have e := char.contDiffAt.comp (v,u) (contDiffAt_fst.snd.snd.mul (phase_shape_smooth s k hv u))
  change ContDiffAt ℝ ∞ (fun x : FlightScale × ℝ => movingAmplitude g s k j l x.1 x.2) (v,u)
  simp only [movingAmplitude,wallAmplitude,div_eq_mul_inv]
  exact (((f.mul ((contDiffAt_const.mul c).inv z)).mul (q.pow j)).mul (r.pow l)).mul e

theorem moving_amplitude_support (g : 𝓢(ℝ,ℂ)) (s : Bool) (k : ℝ) (j l : ℕ)
    (v : FlightScale) :
    tsupport (movingAmplitude g s k j l v) ⊆ tsupport (fun u : ℝ => (𝓕 g) u) := by
  apply closure_mono
  intro u hu e
  change (𝓕 g) u=0 at e
  exact hu (by simp [movingAmplitude,e])

end
end SlabHeat3D
