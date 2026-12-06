import SlabHeat3D.Limit222Size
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

/-- The exact factor in (222), with the input grade of the restarted tower. -/
def weight222 (l K : ℕ) (ℓ δ : ℝ) (i : ℕ) :=
  damping214 l K i+ℓ*δ*((2*(l+i)+4:ℕ):ℝ)

theorem weight_nonneg222 (l K : ℕ) {ℓ δ : ℝ} (lp : 0≤ℓ) (dp : 0≤δ) (i : ℕ) :
    0≤weight222 l K ℓ δ i :=
  add_nonneg (damping_pos215 ..) (by positivity)

/-- (215) is used only to justify summation and subsequence extraction.
Its constant c will not multiply the limiting series. -/
theorem summable222 (l K : ℕ) {B ℓ δ c : ℝ}
    (lp : 0≤ℓ) (dp : 0≤δ) (cp : 0≤c) :
    Summable (fun i => weight222 l K ℓ δ i*
      (timeFactor218 B (2*(l+i)+4)*size221 l K c i)) := by
  let A := Real.sqrt (B*2)*(1+ℓ*δ)
  have ap : 0≤A := by unfold A; positivity
  let C := (A+2)*(2*(l:ℝ)+7)^4+c
  have cp' : 0≤C := by unfold C; positivity
  refine Summable.of_nonneg_of_le (fun i => mul_nonneg (weight_nonneg222 l K lp dp i)
    (mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (Real.exp_pos _).le (product_pos215 ..).le)))
    ?_ (summable221 l K cp')
  intro i
  let j := 2*(l+i)+4
  let Q := product215 l K i
  let s := damping214 l K i
  let f := Real.sqrt (j.factorial:ℝ)
  let x := Real.exp (c*((i:ℝ)+1)^6)
  have fp : 0≤f := Real.sqrt_nonneg _
  have xp : 0≤x := (Real.exp_pos _).le
  have qp : 0≤Q := (product_pos215 ..).le
  have sp : 0≤s := damping_pos215 ..
  have jp : 0≤(j:ℝ) := by positivity
  have b : A*((j:ℝ)+1)*f*x≤Real.exp (C*((i:ℝ)+2)^6) := by
    refine (mul_le_mul_of_nonneg_right (factorial_cost221 j ap) xp).trans ?_
    unfold x
    rw [←Real.exp_add,Real.exp_le_exp]
    exact powers221 l (by positivity) cp i 2 (by decide)
  have r : (s+ℓ*δ*(j:ℝ))*Q≤(1+ℓ*δ)*((j:ℝ)+1)*(Q+s*Q) := by
    have t : 1≤(1+ℓ*δ)*((j:ℝ)+1) :=
      one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (by positivity))
        (le_add_of_nonneg_left jp)
    rw [add_mul s,mul_add _ Q,add_comm (s*Q)]
    exact add_le_add (mul_le_mul_of_nonneg_right
      (mul_le_mul (le_add_of_nonneg_left zero_le_one) (le_add_of_nonneg_right zero_le_one)
        jp (by positivity)) qp) (le_mul_of_one_le_left (by positivity) t)
  have q : Q+s*Q≤Q/q215 l K i+Q+s*Q :=
    add_le_add (le_add_of_nonneg_left (div_nonneg qp (q_pos215 ..).le)) le_rfl
  change (s+ℓ*δ*(j:ℝ))*(Real.sqrt ((j.factorial:ℝ)*B*2)*(x*Q))≤
    Real.exp (C*((i:ℝ)+2)^6)*(Q/q215 l K i+Q+s*Q)
  rw [mul_assoc (j.factorial:ℝ),Real.sqrt_mul (by positivity)]
  refine le_trans ?_ (mul_le_mul b q (by positivity) (Real.exp_pos _).le)
  have h := mul_le_mul_of_nonneg_left r (show 0≤f*Real.sqrt (B*2)*x by positivity)
  unfold A f at *
  linarith only [h]

end
end SlabHeat3D.EulerSum
