import SlabHeat3D.MacroDensityLimits
namespace SlabHeat3D
open Finset MeasureTheory Set
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Interval Topology NNReal ComplexConjugate
open Filter Asymptotics

open scoped Matrix
variable {ι : Type*} [Fintype ι]

/-- Pass from the complex bilinear bound in R6 (44) to the exact
operator inequality used in R21. Conjugate only the dual test. -/
theorem input_row_mass {K : ι → ι → ℂ} {C : ℝ} (hc : 0≤C)
    (h : PairBound K C) (x : ι → ℂ) :
    cMass (fun j => ∑ i,x i*K i j)≤C^2*cMass x := by
  let y := fun j => ∑ i,x i*K i j
  have e : cPair K x (fun j => conj (y j))=(cMass y:ℂ) := by
    unfold cPair cMass
    rw [sum_comm,Complex.ofReal_sum]
    apply sum_congr rfl; intro j _
    rw [←sum_mul,Complex.ofReal_pow,←Complex.conj_mul',mul_comm]
  have a := h x (fun j => conj (y j))
  rw [e,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (c_mass_nonneg y),
    show cLength (fun j => conj (y j))=cLength y by simp [cLength,cMass],
    ←c_length_sq,sq] at a
  have p : cLength y≤C*cLength x := by
    rcases (coeff_nonneg y).eq_or_lt with z|q
    · exact z.ge.trans (mul_nonneg hc (coeff_nonneg x))
    exact le_of_mul_le_mul_right a q
  simpa only [mul_pow,c_length_sq] using pow_le_pow_left₀ (coeff_nonneg y) p 2

theorem input_pair_scale {K : ι → ι → ℂ} {C : ℝ} (h : PairBound K C) (a : ℂ) :
    PairBound (fun i j => a*K i j) (‖a‖*C) := by
  intro x y
  have e : cPair (fun i j => a*K i j) x y=a*cPair K x y := by
    simp only [cPair,mul_sum,mul_left_comm _ a,mul_assoc]
  rw [e,norm_mul,mul_assoc,mul_assoc]
  exact (mul_le_mul_of_nonneg_left (h x y) (norm_nonneg _)).trans_eq (by ring)

theorem input_pair_integral {s : Set ℝ} {K : ℝ → ι → ι → ℂ}
    (i : ∀ a b,IntegrableOn (fun t => K t a b) s) (x y : ι → ℂ) :
    cPair (fun a b => ∫ t in s,K t a b) x y=∫ t in s,cPair (K t) x y := by
  have p (a b) := ((i a b).const_mul (x a)).mul_const (y b)
  unfold cPair
  rw [integral_finset_sum _ (fun a _ => integrable_finset_sum _ (fun b _ => p a b))]
  apply sum_congr rfl; intro a _
  rw [integral_finset_sum _ (fun b _ => p a b)]
  simp only [integral_mul_const,integral_const_mul]

end
end SlabHeat3D
