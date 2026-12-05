import SlabHeat3D.DiagonalDriftFirstLine
namespace SlabHeat3D
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false


open scoped ComplexConjugate
variable {Z : Type*} [Fintype Z]

theorem coeff_length (x : Z → ℂ) : cLength x=‖WithLp.toLp 2 x‖ :=
  (EuclideanSpace.norm_eq (WithLp.toLp 2 x)).symm

theorem coeff_nonneg (x : Z → ℂ) : 0≤cLength x := Real.sqrt_nonneg _

theorem coeff_zero {x : Z → ℂ} (h : cLength x≤0) : x=0 := by
  rw [coeff_length] at h
  have e := norm_eq_zero.mp (le_antisymm h (norm_nonneg _))
  exact congrArg WithLp.ofLp e

theorem coeff_add (x y : Z → ℂ) : cLength (x+y)≤cLength x+cLength y := by
  simp only [coeff_length,WithLp.toLp_add]; exact norm_add_le _ _

theorem coeff_sub (x y : Z → ℂ) : cLength (x-y)≤cLength x+cLength y := by
  simp only [coeff_length,WithLp.toLp_sub]; exact norm_sub_le _ _

theorem coeff_smul (c : ℂ) (x : Z → ℂ) : cLength (c • x)=‖c‖*cLength x := by
  simp only [coeff_length,WithLp.toLp_smul,norm_smul]

theorem coeff_sum {Y : Type*} (s : Finset Y) (f : Y → Z → ℂ) (r : ℝ)
    (h : ∀ i ∈ s,cLength (f i)≤r) :
    cLength (fun t => ∑ i ∈ s,f i t)≤(s.card:ℝ)*r := by
  rw [show (fun t => ∑ i ∈ s,f i t)=∑ i ∈ s,f i by funext t; rw [sum_apply],
    coeff_length,WithLp.toLp_sum]
  refine (norm_sum_le _ _).trans ?_
  simpa only [coeff_length,nsmul_eq_mul] using sum_le_card_nsmul s (fun i => cLength (f i)) r h

theorem coeff_of_square {x y : Z → ℂ} {r : ℝ} (hr : 0≤r)
    (h : (∑ i,‖x i‖^2)≤r^2*cMass y) : cLength x≤r*cLength y := by
  simpa only [cLength,cMass,Real.sqrt_mul (sq_nonneg r),Real.sqrt_sq hr] using Real.sqrt_le_sqrt h

theorem pair_count (k : ℕ) : (Fintype.card (LegPair k):ℝ)≤(k:ℝ)^2 := by
  rw [Fintype.card_coe,card_powersetCard,card_univ,Fintype.card_fin]
  exact_mod_cast Nat.choose_le_pow k 2

/-- Transposition retains the same operator bound. Apply the
bilinear estimate to the entire output, without entrywise losses. -/
theorem transpose_coeff_bound {A : Z → Z → ℝ} {c : ℝ} (hc : 0≤c)
    (ha : ArrayOperatorBound A c) (x : Z → ℂ) :
    cLength (fun i => ∑ r,(A r i:ℂ)*x r)≤c*cLength x := by
  let y := fun i => ∑ r,(A r i:ℂ)*x r
  have e : (∑ r,∑ i,(A r i:ℂ)*(conj (y i)*x r))=(cMass y:ℂ) := by
    unfold cMass
    rw [Complex.ofReal_sum,sum_comm]
    apply sum_congr rfl; intro i _
    rw [Complex.ofReal_pow,←Complex.conj_mul']
    change _=conj (y i)*(∑ r,(A r i:ℂ)*x r)
    rw [mul_sum]
    exact sum_congr rfl (fun _ _ => mul_left_comm _ _ _)
  have h := array_sesquilinear_bound hc ha y x
  rw [e,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (c_mass_nonneg _),←c_length_sq] at h
  change cLength y^2≤c*(cLength y*cLength x) at h
  change cLength y≤_
  rcases (coeff_nonneg y).eq_or_lt with hz|hp
  · exact hz.ge.trans (mul_nonneg hc (coeff_nonneg x))
  rw [sq,mul_left_comm c] at h
  exact le_of_mul_le_mul_left h hp

end
end SlabHeat3D
