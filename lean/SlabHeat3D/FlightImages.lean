import SlabHeat3D.WallAmplitude
namespace SlabHeat3D
open Finset MeasureTheory Set Filter
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate SchwartzMap FourierTransform Matrix
variable {n M : ℕ} [NeZero M]
local notation "N" => Fin (n+1)
local notation "I" => Complex.I

/-- Wall ahead of image j, counting the initial packet as image zero. -/
def imageWall (w : Bool) : ℕ → Bool
  | 0 => w
  | j+1 => !(imageWall w j)

def wallRow (n : ℕ) (v : Bool) : ℝ := if v then n else 0

def imageCenter (n : ℕ) (w : Bool) (b : ℝ) : ℕ → ℝ
  | 0 => b
  | j+1 => 2*wallRow n (imageWall w j)-imageCenter n w b j

theorem image_normal_sign (w : Bool) (j : ℕ) :
    (-1:ℝ)^j*waveSign (imageWall w j)=waveSign w := by
  induction j with
  | zero => simp [imageWall]
  | succ j ih => rw [pow_succ,imageWall,wave_sign_flip]; linear_combination ih

def imagePhase (n : ℕ) (w : Bool) (b : ℝ) (j : ℕ) (h r : ℝ) :=
  flightChar ((-1)^j*h*(r-imageCenter n w b j))

theorem image_phase_shift (n : ℕ) (w : Bool) (b : ℝ) (j : ℕ) (h r a : ℝ) :
    imagePhase n w b j h (r+a)=imagePhase n w b j h r*flightChar ((-1)^j*h*a) := by
  unfold imagePhase
  rw [←flight_char_add]
  congr 1
  ring

theorem image_phase_wall (n : ℕ) (w : Bool) (b : ℝ) (j : ℕ) (h : ℝ) :
    imagePhase n w b (j+1) h (wallRow n (imageWall w j))=
      imagePhase n w b j h (wallRow n (imageWall w j)) := by
  unfold imagePhase
  rw [imageCenter,pow_succ]
  congr 1
  ring

/-- The successive factors of (46) are identical as functions of h,
since the outward normal flips at the same time as the wave number. -/
theorem image_reflection_factor (d : ℝ) (s w : Bool) (j : ℕ) (h : ℝ) :
    let θ := waveSign (imageWall w j)*((-1:ℝ)^j*h)
    (-(flightChar θ-1+flightRate d s h))/(flightChar (-θ)-1+flightRate d s h)=
      wallAmplitude d s w h := by
  have e := image_normal_sign w j
  dsimp only
  rw [mul_comm (waveSign _),mul_right_comm,e,wallAmplitude,wallFactor,wallFactor,
    wave_sign_flip,neg_mul]

theorem image_phase_pair (h : ℝ) (j : ℕ) :
    flightChar ((-1)^j*h*(-1))+flightChar ((-1)^j*h*1)=2*(Real.cos h:ℂ) := by
  have e (a : ℝ) : flightChar (-a)+flightChar a=2*(Real.cos a:ℂ) := by
    rw [flightChar,flightChar,Complex.ofReal_cos,Complex.exp_mul_I,Complex.exp_mul_I,
      Complex.ofReal_neg,Complex.cos_neg,Complex.sin_neg]
    ring
  rw [mul_neg_one,mul_one,e]
  rcases neg_one_pow_eq_or ℝ j with t|t <;> simp [t]

end
end SlabHeat3D
