import SlabHeat3D.Decay226Envelope
import SlabHeat3D.Decay226Weight
import SlabHeat3D.Decay226Damped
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

def tailCost226 (l : ℕ) (ℓ c : ℝ) :=
  (1+ℓ)*Real.sqrt 2*(∑' h,growingMajorant (degree226 l 1+1) (tailBase226 c) h)

theorem tailCost_nonneg226 (l : ℕ) (c : ℝ) (lp : 0≤ℓ) : 0≤tailCost226 l ℓ c :=
  mul_nonneg (by positivity) (tsum_nonneg (growing_majorant_nonneg _
    (zero_le_one.trans (le_max_left ..))))

theorem tail_term226 (ap : 0<a) (cp : 0<c) (lp : 0≤ℓ) (dp : δ≤1)
    {N L : ℕ → ℝ} (np : ∀ i,0≤N i) (pos : ∀ i,0≤L i)
    (step : step226 l K a c N L) (h : ℕ) :
    weight222 l K ℓ δ (K+h+1)*N (K+h+1)≤
      ((1+ℓ)*Real.sqrt 2*Real.sqrt (((K:ℝ)+1)*L K))*
        growingMajorant (degree226 l 1+1) (tailBase226 c) h := by
  have d : Real.sqrt (damping214 l K (K+h+1))≤
      Real.sqrt ((K:ℝ)+1)*layerFactor (degree226 l 1+1) (h+2)*Real.exp (windowExponent h/2) := by
    rw [damp221,Real.sqrt_mul (by positivity),←Real.exp_half]
    exact mul_le_mul_of_nonneg_right (degree_tail226 ..) (Real.exp_pos _).le
  refine (tail_weight226 ap lp dp np pos step h).trans ?_
  have e := damped226 ap cp pos step h
  refine (mul_le_mul (mul_le_mul_of_nonneg_left d (by positivity : 0≤(1+ℓ)*Real.sqrt 2))
    e (Real.sqrt_nonneg _) (mul_nonneg (by positivity)
      ((Real.sqrt_nonneg _).trans d))).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (envelope226 l c h) (by positivity))
  rw [Real.sqrt_mul (by positivity : 0≤(K:ℝ)+1),sub_div,sub_eq_add_neg,Real.exp_add]
  ring

/-- R24 (226). The majorant remaining after extracting √((K+1)L_K)
depends only on the fixed l, ℓ and c. -/
theorem tail226 (ap : 0<a) (cp : 0<c) (lp : 0≤ℓ) (dp : δ≤1)
    {N L : ℕ → ℝ} (np : ∀ i,0≤N i) (pos : ∀ i,0≤L i)
    (step : step226 l K a c N L) (sm : Summable (fun i => weight222 l K ℓ δ i*N i)) :
    (∑' h,weight222 l K ℓ δ (h+(K+1))*N (h+(K+1)))≤
      tailCost226 l ℓ c*Real.sqrt (((K:ℝ)+1)*L K) := by
  have g := growing_majorant_summable (degree226 l 1+1)
    (show 1≤tailBase226 c from le_max_left ..)
  let D := (1+ℓ)*Real.sqrt 2*Real.sqrt (((K:ℝ)+1)*L K)
  refine (((summable_nat_add_iff (K+1)).mpr sm).tsum_le_tsum ?_ (g.mul_left D)).trans_eq ?_
  · intro h
    rw [show h+(K+1)=K+h+1 by omega]
    exact tail_term226 ap cp lp dp np pos step h
  · rw [g.tsum_mul_left]
    unfold D tailCost226
    ring

end
end SlabHeat3D.EulerSum
