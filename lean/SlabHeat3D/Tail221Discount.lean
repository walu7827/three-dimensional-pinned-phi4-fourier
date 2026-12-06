import SlabHeat3D.Tail221Cut
import SlabHeat3D.Tail221Degree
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

/-- The factor left by (212) and the raise fits inside the sixth-power
allowance of (215), including the factorial of the *output* grade. -/
theorem read_cost221 (l : ℕ) (ν : ℝ) {B H c : ℝ} (hb : 0≤B) (hp : 0≤H) (cp : 0≤c) :
    ∃ C : ℝ,0≤C ∧ ∀ i : ℕ,
      let k := 2*(l+i)+3
      H*readCost218 B k*(((k:ℝ)+1)*Real.sqrt ((1/ν^2)^3))*Real.exp (c*((i:ℝ)+1)^6)
        ≤Real.exp (C*((i:ℝ)+2)^6) := by
  let A := H*Real.sqrt ((2+2*B^2)*B*2)*Real.sqrt ((1/ν^2)^3)
  have ap : 0≤A := by unfold A; positivity
  refine ⟨(A+2)*(2*(l:ℝ)+7)^2+c,by positivity,fun i => ?_⟩
  let k := 2*(l+i)+3
  have e : H*readCost218 B k*(((k:ℝ)+1)*Real.sqrt ((1/ν^2)^3))=
      A*((k:ℝ)+1)*Real.sqrt ((k+3).factorial:ℝ) := by
    unfold readCost218 A
    rw [←mul_assoc ((2+2*B^2)*B),Real.sqrt_mul (by positivity)]
    ring
  dsimp only
  rw [e]
  have h : A*((k:ℝ)+1)*Real.sqrt ((k+3).factorial:ℝ)≤
      Real.exp ((A+2)*(((k+3:ℕ):ℝ)+1)^2) := by
    refine le_trans ?_ (factorial_cost221 (k+3) ap)
    gcongr
    simp
  refine (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le).trans ?_
  rw [←Real.exp_add,Real.exp_le_exp]
  exact absorb221 l (by positivity) cp i

/-- The remaining quarter power of n pays the entire growing cost. -/
theorem last_zero221 (l K : ℕ) {C : ℝ} (cp : 0≤C) :
    Tendsto (fun n : ℕ => Real.sqrt n*Real.exp (C*((last221 K n:ℝ)+2)^6)*
      product215 l K (last221 K n)) atTop (𝓝 0) := by
  let c := C*((K:ℝ)+2)^6
  refine squeeze_zero' (Eventually.of_forall fun n => mul_nonneg (by positivity)
    (product_pos215 ..).le) ?_ (last_ratio_zero c 1)
  filter_upwards [eventually_gt_atTop 0] with n hn
  have h : Real.exp (C*((last221 K n:ℝ)+2)^6)≤layerFactor c (windowCount n+1+1) := by
    unfold last221 layerFactor
    push_cast
    rw [show (windowCount n:ℝ)+1+1+1=(windowCount n:ℝ)+3 by ring]
    exact Real.exp_le_exp.mpr (shift_six221 K cp _)
  have e := last_ratio_identity c zero_lt_one hn
  rw [one_pow,mul_one] at e
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul h (last_product221 l K n hn) (product_pos215 ..).le
      (layer_factor_pos ..).le) (Real.sqrt_nonneg _)).trans_eq ?_
  rw [e,mul_comm,div_mul_cancel₀ _ (by positivity : Real.sqrt n≠0)]

end
end SlabHeat3D.EulerSum
