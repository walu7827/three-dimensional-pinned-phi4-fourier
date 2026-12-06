import SlabHeat3D.IntegratedLayerBound
namespace SlabHeat3D
open Finset MeasureTheory Set
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Interval Topology NNReal ComplexConjugate

/-- Product of q_h = ε √R_h starting with the second interval.
Array entry zero denotes the first interval. -/
def qProduct (ε : ℝ) (R : ℕ → ℝ) (j : ℕ) :=
  ∏ i ∈ range j,if i=0 then 1 else ε*Real.sqrt (R i)

theorem q_product_identity (ε : ℝ) (R : ℕ → ℝ) (j : ℕ) :
    qProduct ε R (j+1)=ε^j*laterProduct R (j+1) := by
  induction j with
  | zero => simp [qProduct,later_product_one]
  | succ j ih =>
    unfold qProduct at *
    rw [prod_range_succ,ih,if_neg (Nat.succ_ne_zero _),later_product_step R (Nat.succ_pos j),
      pow_succ]
    ring

def sourceRate (c C : ℝ) := c+(C+1)*7^4

theorem layer_factor_mono {c : ℝ} (hc : 0≤c) {j k : ℕ} (h : j≤k) :
    layerFactor c j≤layerFactor c k := by
  unfold layerFactor
  gcongr

/-- Absorb the Gram error and the factorial at their own layer.
The exponent is independent of the final truncation index. -/
theorem local_layer_constants {C : ℝ} (hc : 0≤C) (c : ℝ) (l : ℕ) :
    Real.exp (C*(2*(l:ℝ)+5)^4)*layerFactor c l≤layerFactor (sourceRate c C) l ∧
    Real.sqrt (2*(Nat.factorial (2*l+4):ℝ))*layerFactor c l≤layerFactor (sourceRate c C) l := by
  let x := (l:ℝ)+1
  let y := 2*(l:ℝ)+5
  have xp : 1≤x := by unfold x; simp
  have yp : 1≤y := by unfold y; linarith [Nat.cast_nonneg (α:=ℝ) l]
  have q : y^4≤7^4*x^6 := by
    have e : y≤7*x := by unfold y x; linarith [Nat.cast_nonneg (α:=ℝ) l]
    calc
      _ ≤ (7*x)^4 := pow_le_pow_left₀ (by linarith) e _
      _ ≤ _ := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ xp (by decide)) (by norm_num)
  have p : Real.sqrt (2*(Nat.factorial (2*l+4):ℝ))≤Real.exp (y^4) := by
    have f := factorial_exp_square (2*l+4)
    rw [show ((2*l+4:ℕ):ℝ)+1=y by unfold y; push_cast; ring] at f
    apply Real.sqrt_le_iff.mpr
    refine ⟨(Real.exp_pos _).le,?_⟩
    have two : (2:ℝ)≤Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    apply (mul_le_mul two f (by positivity) (Real.exp_pos _).le).trans
    rw [←Real.exp_add,sq (Real.exp _),←Real.exp_add]
    exact Real.exp_le_exp.mpr (by
      linarith [one_le_pow₀ (n:=4) yp,pow_le_pow_right₀ yp (by decide : 2≤4)])
  have le : Real.exp ((C+1)*y^4)*layerFactor c l≤layerFactor (sourceRate c C) l := by
    unfold layerFactor sourceRate
    rw [←Real.exp_add]
    exact Real.exp_le_exp.mpr (by
      change (C+1)*y^4+c*x^6≤(c+(C+1)*7^4)*x^6
      linarith only [mul_le_mul_of_nonneg_left q (by linarith : 0≤C+1)])
  constructor
  · exact le_trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
        (pow_nonneg (zero_le_one.trans yp) 4))) (layer_factor_pos c l).le) le
  · refine le_trans (mul_le_mul_of_nonneg_right (p.trans ?_) (layer_factor_pos c l).le) le
    exact Real.exp_le_exp.mpr (by nlinarith [pow_nonneg (zero_le_one.trans yp) 4])

end
end SlabHeat3D
