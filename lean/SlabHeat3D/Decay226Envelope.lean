import SlabHeat3D.Decay226Front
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

variable {a c ℓ δ : ℝ} {l K : ℕ}

/-- Pull the board-independent K factor outside the summable h series. -/
theorem degree_tail226 (l K h : ℕ) :
    Real.sqrt (degree226 l (K+h+1))≤Real.sqrt ((K:ℝ)+1)*
      layerFactor (degree226 l 1+1) (h+2) := by
  have e : degree226 l (K+h+1)≤((K:ℝ)+1)*degree226 l (h+1) := by
    unfold degree226
    push_cast
    have kp := Nat.cast_nonneg (α:=ℝ) K
    nlinarith [mul_nonneg kp (Nat.cast_nonneg (α:=ℝ) h),
      mul_nonneg kp (Nat.cast_nonneg (α:=ℝ) l)]
  refine (Real.sqrt_le_sqrt e).trans ?_
  rw [Real.sqrt_mul (by positivity : 0≤(K:ℝ)+1)]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  unfold layerFactor
  push_cast
  refine le_trans ?_ (Real.add_one_le_exp _)
  have jp := degree_pos226 l 1
  have hp := Nat.cast_nonneg (α:=ℝ) h
  have v : (h:ℝ)+1≤((h:ℝ)+2+1)^6 := by
    have u := pow_le_pow_right₀ (show 1≤(h:ℝ)+2+1 by linarith) (by decide : 1≤6)
    rw [pow_one] at u
    linarith
  have w := (degree_front226 l h).trans (mul_le_mul (le_add_of_nonneg_right zero_le_one) v (by linarith) (by linarith))
  nlinarith only [w,Real.sq_sqrt (degree_pos226 l (h+1)).le,
    sq_nonneg (Real.sqrt (degree226 l (h+1))-1)]

def tailBase226 (c : ℝ) := max 1 (Real.sqrt (2*c))

theorem envelope226 (l : ℕ) (c : ℝ) (h : ℕ) :
    layerFactor (degree226 l 1+1) (h+2)*Real.sqrt (2*c)^h*
      Real.exp ((windowExponent h-windowTotal h)/2)≤
    growingMajorant (degree226 l 1+1) (tailBase226 c) h := by
  have u : 1≤tailBase226 c := le_max_left ..
  have e : Real.sqrt (2*c)^h≤tailBase226 c^(h+2) :=
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right 1 _) h).trans
      (pow_le_pow_right₀ u (by omega))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e (layer_factor_pos ..).le)
    (Real.exp_pos _).le

end
end SlabHeat3D.EulerSum
