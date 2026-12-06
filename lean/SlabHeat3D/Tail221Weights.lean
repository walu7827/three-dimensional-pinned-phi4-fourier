import SlabHeat3D.Tail221Discount
import SlabHeat3D.SummableLayerWeights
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

/-- In the damped range, Q/q is exactly the preceding product.
The exponent in the last bound retains one positive geometric term. -/
theorem weights221 (l K h : ℕ) :
    let i := K+h+1
    let Q := product215 l K i
    let j := ((2*(l+i)+4:ℕ):ℝ)
    let d := Real.exp ((windowExponent h-windowTotal h)/2)
    Q/q215 l K i≤d ∧ Q≤d ∧ damping214 l K i*Q≤Real.sqrt j*d := by
  dsimp only
  have v : 0≤windowExponent h := mul_nonneg (by norm_num) (pow_nonneg window_ratio_pos.le h)
  have q := product_discount221 l K h
  have z := q_discount221 l K h
  have r : product215 l K (K+h+1)≤Real.exp (-(windowTotal h/2)-windowExponent h/2) := by
    rw [product215,sub_eq_add_neg,Real.exp_add]
    exact mul_le_mul q z (q_pos215 ..).le (Real.exp_pos _).le
  refine ⟨?_,r.trans (Real.exp_le_exp.mpr (by linarith)),?_⟩
  · rw [product215,mul_div_cancel_right₀ _ (q_pos215 ..).ne']
    exact q.trans (Real.exp_le_exp.mpr (by linarith))
  let j := ((2*(l+(K+h+1))+4:ℕ):ℝ)
  let s := damping214 l K (K+h+1)
  have sp : 0≤s := damping_pos215 ..
  have jp : 0≤j := by positivity
  have e : s*q215 l K (K+h+1)≤Real.sqrt s := by
    change s*(Real.sqrt (1+s))⁻¹≤_
    rw [←div_eq_mul_inv,div_le_iff₀ (by positivity)]
    exact (Real.mul_self_sqrt sp).symm.le.trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_nonneg _))
  rw [product215,mul_left_comm]
  refine (mul_le_mul q e (mul_nonneg sp (q_pos215 ..).le) (Real.exp_pos _).le).trans_eq ?_
  unfold s
  rw [damp221,Real.sqrt_mul jp,←Real.exp_half,mul_left_comm,←Real.exp_add]
  congr 2
  ring

theorem weight_ratio221 (l K h : ℕ) {C : ℝ} (cp : 0≤C) :
    let i := K+h+1
    let Q := product215 l K i
    Real.exp (C*((i:ℝ)+2)^6)*(Q/q215 l K i+Q+damping214 l K i*Q)≤
      growingMajorant (C*((K:ℝ)+3)^6+(2*((l:ℝ)+K)+9)) 1 h := by
  dsimp only
  let j := ((2*(l+(K+h+1))+4:ℕ):ℝ)
  let d := Real.exp ((windowExponent h-windowTotal h)/2)
  let A := 2*((l:ℝ)+K)+9
  have hp : 0≤(h:ℝ) := by positivity
  have jp : 0≤j := by positivity
  have sq : Real.sqrt j≤j+1 := by nlinarith [Real.sq_sqrt jp]
  have b : 1+1+Real.sqrt j≤Real.exp (A*((h:ℝ)+3)^6) := by
    refine le_trans ?_ (Real.add_one_le_exp _)
    have v := mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (show 1≤(h:ℝ)+3 by linarith) (by decide : 1≤6))
      (show 0≤A by unfold A; positivity)
    unfold j at sq ⊢
    unfold A at *
    push_cast at sq ⊢
    rw [pow_one] at v
    nlinarith [Nat.cast_nonneg (α:=ℝ) l,Nat.cast_nonneg (α:=ℝ) K]
  obtain ⟨q,r,s⟩ := weights221 l K h
  have t := add_le_add (add_le_add q r) s
  have u : d+d+Real.sqrt j*d≤Real.exp (A*((h:ℝ)+3)^6)*d := by
    exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right b (Real.exp_pos _).le)
  refine (mul_le_mul_of_nonneg_left (t.trans u) (Real.exp_pos _).le).trans ?_
  rw [growingMajorant,one_pow,mul_one,←mul_assoc,←Real.exp_add,layerFactor]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  apply Real.exp_le_exp.mpr
  push_cast
  rw [show (h:ℝ)+2+1=(h:ℝ)+3 by ring,add_mul (C*((K:ℝ)+3)^6)]
  refine add_le_add ?_ le_rfl
  rw [mul_assoc,←mul_pow]
  apply mul_le_mul_of_nonneg_left _ cp
  apply pow_le_pow_left₀ (by positivity)
  nlinarith [Nat.cast_nonneg (α:=ℝ) K]

/-- Common summable envelope in R24 §6. The two generator errors
use the first two weights and the damping uses the last one. -/
def major221 (l K : ℕ) (C : ℝ) (i : ℕ) :=
  let Q := product215 l K i
  Real.exp (C*((i:ℝ)+2)^6)*(Q/q215 l K i+Q+damping214 l K i*Q)

theorem major_nonneg221 (l K : ℕ) (C : ℝ) (i : ℕ) : 0≤major221 l K C i := by
  have := product_pos215 l K i
  have := q_pos215 l K i
  have := damping_pos215 l K i
  unfold major221
  dsimp only
  positivity

theorem summable221 (l K : ℕ) {C : ℝ} (cp : 0≤C) : Summable (major221 l K C) := by
  apply (summable_nat_add_iff (K+1)).mp
  refine Summable.of_nonneg_of_le (fun _ => major_nonneg221 ..) ?_
    (growing_majorant_summable (C*((K:ℝ)+3)^6+(2*((l:ℝ)+K)+9)) (le_refl 1))
  intro h
  rw [show h+(K+1)=K+h+1 by omega]
  exact weight_ratio221 l K h cp

end
end SlabHeat3D.EulerSum
