import SlabHeat3D.PhysicalImageFields
import SlabHeat3D.PhysicalEnvelope
import SlabHeat3D.DampedNormalBoundary
namespace SlabHeat3D
open Finset MeasureTheory Set Filter
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate SchwartzMap FourierTransform Matrix
variable {n M : ℕ} [NeZero M]
local notation "N" => Fin (n+1)
local notation "I" => Complex.I

theorem wave_sign_sq (s : Bool) : waveSign s^2=1 := by cases s <;> norm_num [waveSign]

theorem wave_sign_flip (s : Bool) : waveSign (!s)= -waveSign s := by
  cases s <;> simp [waveSign]

/-- Time exponent for the two energy polarizations. -/
def flightRate (d : ℝ) (s : Bool) (h : ℝ) : ℂ := -(waveSign s*bandFrequency d h : ℝ)*I

def flightChar (x : ℝ) := Complex.exp ((x:ℂ)*I)

theorem flight_char_add (a b : ℝ) : flightChar (a+b)=flightChar a*flightChar b := by
  rw [flightChar,Complex.ofReal_add,add_mul,Complex.exp_add]
  rfl

/-- Ghost minus wall plus wall velocity, divided by the incident wall value.
Here w is the *first* wall (right = true). Its sign times the direction
of the j-th image is unchanged when both flip. -/
def wallFactor (d : ℝ) (s w : Bool) (h : ℝ) :=
  flightChar (waveSign w*h)-1+flightRate d s h

def wallAmplitude (d : ℝ) (s w : Bool) (h : ℝ) :=
  -wallFactor d s w h/wallFactor d s (!w) h

theorem wall_factor_ne {d : ℝ} (hd : 0<d) (s w : Bool) (h : ℝ) :
    wallFactor d s w h≠0 := by
  have p : waveSign s*bandFrequency d h≠0 := mul_ne_zero
    (by cases s <;> simp [waveSign]) (band_frequency_pos hd h).ne'
  intro e
  have a : flightChar (waveSign w*h)=1+(↑(waveSign s*bandFrequency d h):ℂ)*I := by
    unfold wallFactor flightRate at e
    linear_combination e
  have b := congrArg (fun z : ℂ => ‖z‖^2) a
  dsimp only at b
  rw [flightChar,Complex.norm_exp_ofReal_mul_I,one_pow,Complex.sq_norm,Complex.normSq_apply] at b
  simp at b
  exact p (mul_eq_zero.mpr b)

theorem wall_amplitude_cancel {d : ℝ} (hd : 0<d) (s w : Bool) (h : ℝ) :
    wallFactor d s w h+wallAmplitude d s w h*wallFactor d s (!w) h=0 := by
  rw [wallAmplitude,div_mul_cancel₀ _ (wall_factor_ne hd _ _ _),add_neg_cancel]

theorem wall_amplitude_cont {d : ℝ} (hd : 0<d) (s w : Bool) :
    Continuous (wallAmplitude d s w) := by
  have c (v : Bool) : Continuous (wallFactor d s v) := by
    unfold wallFactor flightChar flightRate bandFrequency
    fun_prop
  exact (c w).neg.div (c _) (wall_factor_ne hd _ _)

theorem wall_factor_power (d : ℝ) (s w : Bool) (h : ℝ) :
    ‖wallFactor d s w h‖^2=(1-Real.cos h)^2+
      (waveSign w*Real.sin h-waveSign s*bandFrequency d h)^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  unfold wallFactor flightChar flightRate
  simp only [Complex.add_re,Complex.sub_re,Complex.add_im,Complex.sub_im,
    Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im]
  cases w <;> simp [waveSign] <;> ring

/-- The energy reflectivity in the paper, written without choosing an
angular representative in [-π,π]. -/
def wallReflectivity (d h : ℝ) :=
  ((1-Real.cos h)^2+(bandFrequency d h-|Real.sin h|)^2)/
    ((1-Real.cos h)^2+(bandFrequency d h+|Real.sin h|)^2)

def firstWall (s : Bool) (k : ℝ) : Bool := decide (0<waveSign s*Real.sin k)

theorem first_wall_sign (s : Bool) (k : ℝ) :
    waveSign (firstWall s k)*Real.sin k=waveSign s*|Real.sin k| := by
  cases s <;> simp [firstWall,waveSign] <;> split <;>
    rw [abs_eq_max_neg] <;> cases max_choice (Real.sin k) (-Real.sin k) <;> grind

theorem wall_amplitude_power (d : ℝ) (s : Bool) (k : ℝ) :
    ‖wallAmplitude d s (firstWall s k) k‖^2=wallReflectivity d k := by
  rw [wallAmplitude,norm_div,norm_neg,div_pow,wall_factor_power,wall_factor_power,
    wave_sign_flip,neg_mul,first_wall_sign,wallReflectivity]
  cases s <;> simp [waveSign] <;> congr 1 <;> ring

theorem wall_reflectivity_lt_one {d : ℝ} (hd : 0<d) {k : ℝ} (hk : Real.sin k≠0) :
    wallReflectivity d k<1 := by
  have a := band_frequency_pos hd k
  have b := abs_pos.mpr hk
  apply (div_lt_one (by positivity : 0<(1-Real.cos k)^2+(bandFrequency d k+|Real.sin k|)^2)).mpr
  nlinarith only [mul_pos a b]

end
end SlabHeat3D
