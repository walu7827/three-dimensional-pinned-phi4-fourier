import SlabHeat3D.ImpactClock
import SlabHeat3D.SignedRead
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
namespace SlabHeat3D
open Finset MeasureTheory Set Filter
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff Real Topology NNReal ENNReal ComplexConjugate SchwartzMap FourierTransform Matrix
variable {n M : ℕ} [NeZero M]
local notation "N" => Fin (n+1)
local notation "I" => Complex.I

/-- R6 (45), (50). Keep the finite size error separate from the window
width. Here a is the hit time in units of n and ℓ*a is d_j. -/
theorem impact_phase_bound {n : ℕ} (hn : 0<n) {T a ρ t : ℝ}
    (ht : t ∈ impactInterval n a ρ) (hb : t ∈ Set.Icc 0 (T*n)) (l q ε ℓ : ℝ) :
    ‖portPhase (l*ε^2/q) t-portPhase (l/q) (ℓ*a)‖≤
      |l/q| *(T*|(n:ℝ)*ε^2-ℓ|+|ℓ| *ρ) := by
  have lip (u v : ℝ) :
      ‖Complex.exp ((u:ℂ)*I)-Complex.exp ((v:ℂ)*I)‖≤|u-v| := by
    rw [show Complex.exp ((u:ℂ)*I)-Complex.exp ((v:ℂ)*I)=
        (Complex.exp (I*((u-v:ℝ):ℂ))-1)*Complex.exp ((v:ℂ)*I) by
          rw [sub_mul,one_mul,←Complex.exp_add,Complex.ofReal_sub]
          ring_nf,
      norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one]
    exact Real.norm_exp_I_mul_ofReal_sub_one_le
  have nn : (0:ℝ)<n := by exact_mod_cast hn
  have left := (le_div_iff₀ nn).mpr ht.1
  have r := (div_le_iff₀ nn).mpr ht.2
  have u : |t/(n:ℝ)-a|≤ρ := abs_le.mpr ⟨by linarith,by linarith⟩
  have v : |t/(n:ℝ)|≤T := by
    rw [abs_of_nonneg (div_nonneg hb.1 nn.le)]
    exact (div_le_iff₀ nn).mpr hb.2
  refine (lip _ _).trans ?_
  rw [show l*ε^2/q*t-l/q*(ℓ*a)=
      l/q*(t/(n:ℝ)*((n:ℝ)*ε^2-ℓ)+ℓ*(t/(n:ℝ)-a)) by
        rw [mul_div_right_comm]
        have e : t/(n:ℝ)*(n:ℝ)=t := div_mul_cancel₀ _ nn.ne'
        linear_combination -(l/q)*ε^2*e,abs_mul]
  refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) (abs_nonneg _)
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right v (abs_nonneg _))
    (mul_le_mul_of_nonneg_left u (abs_nonneg _))

end
end SlabHeat3D
