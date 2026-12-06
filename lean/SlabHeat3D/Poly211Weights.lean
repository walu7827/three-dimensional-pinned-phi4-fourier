import SlabHeat3D.Poly211Physical
import SlabHeat3D.Top210Terms
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

open scoped Real NNReal ENNReal ComplexConjugate
variable {ν : ℝ} (p : 0<ν)
variable {n M : ℕ} [NeZero M] {ε B : ℝ} (a : 0≤ε) (s : 3*ε<ν^4)
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "R₀" => growingWindows B n
local notation "w₀" => fun ξ => paperWeights R₀ (fun _ => 1) ξ
local notation "z" => ((Real.sqrt n:ℂ)⁻¹)
local notation "X" => fun ξ x j => nextLayerX U R₀ (w₀ ξ) x j

/-- The mean at l=i+2 in (210) is precisely the pure-phase input
of (211). The factor n/R_{i+2} is exp(windowExponent i). -/
theorem mean_eq211 (hn : 0<n) (hb : 0≤B) (η : ℝ) (x : ComplexSlots J 2) (i : ℕ) :
    mean210 p a s B η x i=
      (((ε*Real.sqrt n)^i*Real.exp (windowExponent i):ℝ):ℂ)*
        bracket196 p a s B η (phaseV211 U B (η/n) x (i+1)) := by
  let f := grade200 (M:=M) (k:=layerPred (i+1)+2) p a s hn
    (mul_nonneg hb (Nat.cast_nonneg n)) (η/n)
  let y := layerIntegral U (R₀ (i+1)) (portPhase (η/n)) (X (η/n) x (i+1))
  rw [bracket_grade207 p a s hn hb]
  change (ε:ℂ)^i*f (((R₀ (i+1):ℝ):ℂ)⁻¹ • y)=
    _*f (z^(i+1+1) • y)
  rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,←mul_assoc,←mul_assoc]
  congr 1
  have nz : (Real.sqrt n:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have eq : ((n:ℝ):ℂ)=(Real.sqrt n:ℂ)^2 := by
    rw [←Complex.ofReal_pow,Real.sq_sqrt (Nat.cast_nonneg n)]
  rw [growingWindows,Real.exp_neg,Complex.ofReal_mul,eq,Complex.ofReal_inv,
    Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_mul,mul_pow,
    show i+1+1=i+2 from rfl,pow_add,inv_pow,inv_pow]
  field_simp

/-- The other summand at l=j+1 uses all j_l legs of the original
normalized triangular input. No mean-window denominator occurs here. -/
theorem diagonal_eq211 (hn : 0<n) (hb : 0≤B) (η : ℝ) (x : ComplexSlots J 2) (j : ℕ) :
    diagonal210 p a s B η x j=
      (((ε*Real.sqrt n)^(j+1):ℝ):ℂ)*bracket196 p a s B η
        (slots203 (slabV195 U B (η/n) x j).val (D206 ν)) := by
  let f := grade200 (M:=M) (k:=layerPred j+2) p a s hn
    (mul_nonneg hb (Nat.cast_nonneg n)) (η/n)
  let y := layerY U R₀ (w₀ (η/n)) x (j+1)
  rw [bracket_grade207 p a s hn hb]
  change (ε:ℂ)^(j+1)*f (slotsMap203 (D206 ν) y)=
    _*f (slotsMap203 (D206 ν) (z^(j+1) • y))
  rw [map_smul,map_smul,smul_eq_mul,Complex.ofReal_pow,Complex.ofReal_mul,mul_pow,inv_pow]
  have r : (Real.sqrt n:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (by positivity)
  rw [←mul_assoc,mul_assoc ((ε:ℂ)^(j+1)),mul_inv_cancel₀ (pow_ne_zero _ r),mul_one]

/-- The two exact prefactors are bounded with the paper layer fixed
as n grows. No estimate uniform in the retained layer is asserted. -/
theorem weights_bound211 {e : ℕ → ℝ} (a₀ : ∀ n,0≤e n) {ℓ : ℝ}
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*e n^2) atTop (𝓝 ℓ)) (i : ℕ) :
    ∃ K : ℝ,∀ᶠ n in atTop,|(e n*Real.sqrt n)^i*Real.exp (windowExponent i)|≤K ∧
      |(e n*Real.sqrt n)^(i+1)|≤K := by
  obtain ⟨L,_,h⟩ := board190_scale a₀ scale
  refine ⟨max (L^i*Real.exp (windowExponent i)) (L^(i+1)),?_⟩
  filter_upwards [h] with n t
  have v := mul_nonneg (a₀ n) (Real.sqrt_nonneg (n:ℝ))
  rw [abs_of_nonneg (mul_nonneg (pow_nonneg v _) (Real.exp_pos _).le),
    abs_of_nonneg (pow_nonneg v _)]
  exact ⟨(mul_le_mul_of_nonneg_right (pow_le_pow_left₀ v t _) (Real.exp_pos _).le).trans
    (le_max_left ..),(pow_le_pow_left₀ v t _).trans (le_max_right ..)⟩

end
end SlabHeat3D.EulerSum
