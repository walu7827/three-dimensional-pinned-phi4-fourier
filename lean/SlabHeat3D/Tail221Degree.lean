import SlabHeat3D.Energy220Physical
import SlabHeat3D.GrowingLastTerm
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology NNReal ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192
open scoped ContDiff
open PacketTopology Fin.CommRing
open scoped Real SchwartzMap FourierTransform ComplexConjugate

/-- The largest grade in (221) includes the last two new slots.
The two fixed offsets are paid before applying the R21 matrix budget. -/
theorem degree_small221 (l K : ℕ) (C H : ℝ) :
    ∀ᶠ n : ℕ in atTop,∀ ε : ℝ,0≤ε → ε*Real.sqrt n≤H →
      ε*Real.exp (C*(((2*(l+(K+windowCount n))+6:ℕ):ℝ)+1)^4)≤1/10 := by
  let A := (l:ℝ)+K+4
  filter_upwards [growing_degree_small (H:=H) (show 0≤|C| *A^4 by positivity)] with n h ε a e
  refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) a) (h ε a e)
  rw [mul_assoc,←mul_pow]
  apply mul_le_mul (le_abs_self _) _ (by positivity) (abs_nonneg _)
  apply pow_le_pow_left₀ (by positivity)
  unfold A
  push_cast
  nlinarith [Nat.cast_nonneg (α:=ℝ) l,Nat.cast_nonneg (α:=ℝ) K,
    Nat.cast_nonneg (α:=ℝ) (windowCount n)]

theorem shift_six221 (K : ℕ) {c : ℝ} (cp : 0≤c) (i : ℕ) :
    c*((K:ℝ)+i+2)^6≤(c*((K:ℝ)+2)^6)*((i:ℝ)+3)^6 := by
  rw [mul_assoc,←mul_pow]
  gcongr
  nlinarith [Nat.cast_nonneg (α:=ℝ) K,Nat.cast_nonneg (α:=ℝ) i]

/-- Absorb one factorial norm and the number of possible raised slots.
This keeps the exponent independent of the varying layer. -/
theorem factorial_cost221 (j : ℕ) {A : ℝ} (ap : 0≤A) :
    A*((j:ℝ)+1)*Real.sqrt (j.factorial:ℝ)≤Real.exp ((A+2)*((j:ℝ)+1)^2) := by
  have jp : 0≤(j:ℝ) := by positivity
  have e : Real.sqrt (j.factorial:ℝ)≤Real.exp (((j:ℝ)+1)^2) := by
    refine (Real.sqrt_le_sqrt (factorial_exp_square j)).trans ?_
    rw [←Real.exp_half,Real.exp_le_exp]
    linarith [sq_nonneg ((j:ℝ)+1)]
  have b : A≤Real.exp A := by linarith [Real.add_one_le_exp A]
  refine (mul_le_mul (mul_le_mul b (Real.add_one_le_exp (j:ℝ)) (by positivity)
    (Real.exp_pos _).le) e (Real.sqrt_nonneg _) (by positivity)).trans ?_
  rw [←Real.exp_add,←Real.exp_add,Real.exp_le_exp]
  nlinarith [mul_nonneg ap (show 0≤((j:ℝ)+1)^2-1 by nlinarith)]

theorem absorb221 (l : ℕ) {a c : ℝ} (ap : 0≤a) (cp : 0≤c) (i : ℕ) :
    a*(((2*(l+i)+6:ℕ):ℝ)+1)^2+c*((i:ℝ)+1)^6≤
      (a*(2*(l:ℝ)+7)^2+c)*((i:ℝ)+2)^6 := by
  rw [add_mul,mul_assoc]
  apply add_le_add _ (by gcongr; linarith)
  apply mul_le_mul_of_nonneg_left _ ap
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α:=ℝ) i] : 1≤(i:ℝ)+2)
      (by decide : 2≤6)) (sq_nonneg (2*(l:ℝ)+7)))
  rw [←mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  push_cast
  nlinarith [Nat.cast_nonneg (α:=ℝ) i,Nat.cast_nonneg (α:=ℝ) l]

/-- Apply the same maximum-degree budget at every smaller grade. -/
theorem smaller221 {j d : ℕ} (le : j≤d) {C e : ℝ} (ep : 0≤e)
    (small : e*Real.exp (|C| * ((d:ℝ)+1)^4)≤1/10) :
    e*Real.exp (C*((j:ℝ)+1)^4)≤1/10 := by
  refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) ep) small
  exact mul_le_mul (le_abs_self _) (by gcongr) (by positivity) (abs_nonneg _)

end
end SlabHeat3D.EulerSum
