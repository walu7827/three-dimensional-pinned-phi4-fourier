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

theorem tail_weight226 (ap : 0<a) (lp : 0≤ℓ) (dp : δ≤1)
    {N L : ℕ → ℝ} (np : ∀ i,0≤N i) (pos : ∀ i,0≤L i)
    (step : step226 l K a c N L) (h : ℕ) :
    weight222 l K ℓ δ (K+h+1)*N (K+h+1)≤
      (1+ℓ)*Real.sqrt 2*Real.sqrt (damping214 l K (K+h+1))*Real.sqrt (L (K+h)) := by
  let i := K+h+1
  let s := damping214 l K i
  have j : degree226 l i≤s := by
    unfold s i
    rw [damp221]
    exact le_mul_of_one_le_right (degree_pos226 ..).le
      (Real.one_le_exp_iff.mpr (by unfold windowExponent; have := window_ratio_pos; positivity))
  have sp := (degree_pos226 ..).trans_le j
  have w : weight222 l K ℓ δ i≤(1+ℓ)*s := by
    have u := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right lp dp) (degree_pos226 l i).le
    change s+ℓ*δ*degree226 l i≤_
    linarith only [u,mul_le_mul_of_nonneg_left j lp]
  have b : N i^2≤2*L (K+h)/s :=
    (step (K+h)).2.trans (div_le_div_of_nonneg_left (mul_nonneg (by norm_num) (pos _))
      sp (le_add_of_nonneg_left ap.le))
  have q : N i≤Real.sqrt 2*Real.sqrt (L (K+h))/Real.sqrt s := by
    rw [←Real.sqrt_mul (by norm_num : (0:ℝ)≤2),←Real.sqrt_div (mul_nonneg (by norm_num) (pos _))]
    exact (le_abs_self _).trans ((Real.sqrt_sq_eq_abs _).symm.le.trans (Real.sqrt_le_sqrt b))
  refine (mul_le_mul w q (np i) (mul_nonneg (by positivity) sp.le)).trans_eq ?_
  change (1+ℓ)*s*(Real.sqrt 2*Real.sqrt (L (K+h))/Real.sqrt s)=
    (1+ℓ)*Real.sqrt 2*Real.sqrt s*Real.sqrt (L (K+h))
  rw [←mul_div_assoc,div_eq_iff (Real.sqrt_pos_of_pos sp).ne']
  linear_combination -((1+ℓ)*Real.sqrt 2*Real.sqrt (L (K+h)))*Real.sq_sqrt sp.le

end
end SlabHeat3D.EulerSum
