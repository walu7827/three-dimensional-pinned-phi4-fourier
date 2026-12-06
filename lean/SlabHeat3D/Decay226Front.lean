import SlabHeat3D.Decay226Data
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

theorem degree_front226 (l i : ℕ) :
    degree226 l (i+1)≤degree226 l 1*((i:ℝ)+1) := by
  unfold degree226
  push_cast
  nlinarith [Nat.cast_nonneg (α:=ℝ) i,Nat.cast_nonneg (α:=ℝ) l]

theorem front_term226 (ap : 0<a) {D : ℝ} {N L : ℕ → ℝ}
    (np : ∀ i,0≤N i) (step : step226 l K a c N L)
    (decay : ∀ i≤K,L i*((i:ℝ)+1)^10≤D)
    (i : ℕ) (hi : i+1≤K) :
    degree226 l (i+1)*N (i+1)≤degree226 l 1*Real.sqrt (2*D/a)*square226 i := by
  let t := (i:ℝ)+1
  have tp : 1≤t := by unfold t; linarith [Nat.cast_nonneg (α:=ℝ) i]
  have pos : 0<t := zero_lt_one.trans_le tp
  have u := (step i).2
  rw [damping214,if_pos hi,add_zero] at u
  have e : (N (i+1)*t^5)^2≤2*D/a := by
    rw [le_div_iff₀ ap]
    have h := mul_le_mul_of_nonneg_right ((le_div_iff₀ ap).mp u) (pow_nonneg pos.le 10)
    have j : L i*t^10≤D := decay i (by omega)
    linarith only [h,j]
  have b : N (i+1)*t^3≤Real.sqrt (2*D/a) :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ tp (by decide : 3≤5)) (np _)).trans
      ((le_abs_self _).trans ((Real.sqrt_sq_eq_abs _).symm.le.trans (Real.sqrt_le_sqrt e)))
  refine (mul_le_mul_of_nonneg_right (degree_front226 l i) (np _)).trans ?_
  change degree226 l 1*t*N (i+1)≤degree226 l 1*Real.sqrt (2*D/a)*(1/t^2)
  rw [←mul_div_assoc,mul_one,le_div_iff₀ (by positivity : 0<t^2)]
  linarith only [mul_le_mul_of_nonneg_left b (degree_pos226 l 1).le]

end
end SlabHeat3D.EulerSum
