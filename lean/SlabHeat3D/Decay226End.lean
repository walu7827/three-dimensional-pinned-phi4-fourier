import SlabHeat3D.Decay226Product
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

theorem square_le226 (K : ℕ) : square226 K≤1 := by
  have h : 1≤(K:ℝ)+1 := by linarith [Nat.cast_nonneg (α:=ℝ) K]
  exact div_le_one_of_le₀ (one_le_pow₀ h) (by positivity)

theorem end226 {D x : ℝ} (xp : 0≤x)
    (h : x*((K:ℝ)+1)^10≤D) :
    Real.sqrt (((K:ℝ)+1)*x)≤Real.sqrt D*square226 K := by
  let t := (K:ℝ)+1
  have u : 1≤t := by unfold t; linarith [Nat.cast_nonneg (α:=ℝ) K]
  have tp := zero_lt_one.trans_le u
  change Real.sqrt (t*x)≤Real.sqrt D*(1/t^2)
  rw [←mul_div_assoc,mul_one,le_div_iff₀ (by positivity : 0<t^2)]
  have e : (Real.sqrt (t*x)*t^2)^2≤D := by
    rw [mul_pow,Real.sq_sqrt (mul_nonneg tp.le xp)]
    exact (show t*x*(t^2)^2=x*t^5 by ring).le.trans
      ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀ u (by decide : 5≤10)) xp).trans h)
  exact (le_abs_self _).trans ((Real.sqrt_sq_eq_abs _).symm.le.trans (Real.sqrt_le_sqrt e))

end
end SlabHeat3D.EulerSum
