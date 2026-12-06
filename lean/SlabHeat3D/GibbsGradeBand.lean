import SlabHeat3D.LatticePolynomial
import SlabHeat3D.PolynomialAdjoint

namespace SlabHeat3D
open MeasureTheory Function
noncomputable section
variable {n M : ℕ} [NeZero M] {ν g ε : ℝ}
local notation "Pol" => ParityPolynomial (Phase n M)
local notation "G" => gibbs n M ν g ε

def transitK (ν g ε : ℝ) (f : Phase n M → ℝ) (x : Phase n M) :=
  -(n:ℝ)*generator ν g ε 0 f x

/-- Exact interacting even orthogonal grade 2k. Orthogonality uses all
lower even polynomials on this slab and the unmodified Gibbs measure. -/
def GibbsEvenGrade (ν g ε : ℝ) (k : ℕ) (f : Phase n M → ℝ) : Prop :=
  Pol (2*k) f ∧ ∀ j<k,∀ q,Pol (2*j) q → (∫ x,f x*q x ∂gibbs n M ν g ε)=0

theorem physical_transitK_degree (ν g ε : ℝ) {d f} (hf : Pol d f) :
    Pol (d+2) (transitK ν g ε f) := (physical_generator_degree ν g ε 0 hf).scale _

theorem physical_transitK_adjoint_degree (ν g ε : ℝ) {d f} (hf : Pol d f) :
    Pol (d+2) ((transitK ν g ε (f ∘ momentumReverse)) ∘ momentumReverse) :=
  (physical_transitK_degree ν g ε (hf.comp_linear (momentumReversalLinear n M))).comp_linear (momentumReversalLinear n M)

variable (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε)
include hν hg hε

theorem physical_source_exact_grade : GibbsEvenGrade (n:=n) (M:=M) ν g ε 1 transitSource := by
  refine ⟨transit_source_polynomial,?_⟩
  intro j hj q hq
  have hj0 : j=0 := by omega
  subst j
  have h0 : Pol 0 q := hq
  rw [physical_transit_source_pair hν hg hε h0.temperate]
  have e (i : BathPort M) (x : Phase n M) : transitFaceGradient i q x=0 := by
    have h := congrFun (h0.derivative_zero (momentumDirection (heatSite i))) x
    change (fderiv ℝ q x) (momentumDirection (heatSite i))=0 at h
    simp [transitFaceGradient,momentumD,h]
  simp only [e,mul_zero,Finset.sum_const_zero,integral_zero]

/-- Genuine Gibbs matrix elements vanish outside the three neighboring
even grades. In particular lowering by more than two uses the physical
adjoint, not ordinary-degree counting on the trial alone. -/
theorem physical_even_grade_band (hn : 0<n) {j k : ℕ} {a f : Phase n M → ℝ}
    (ha : GibbsEvenGrade ν g ε j a) (hf : GibbsEvenGrade ν g ε k f)
    (gap : k+1<j ∨ j+1<k) : (∫ x,a x*transitK ν g ε f x ∂G)=0 := by
  rcases gap with h|h
  · exact ha.2 (k+1) h _ (by simpa only [Nat.mul_succ] using physical_transitK_degree ν g ε hf.1)
  · rw [show (∫ x,a x*transitK ν g ε f x ∂G)=
        ∫ x,((transitK ν g ε (a ∘ momentumReverse)) ∘ momentumReverse) x*f x ∂G from
      physical_transit_core_adjoint hν hg hε hn ha.1.temperate hf.1.temperate]
    simp_rw [mul_comm _ (f _)]
    exact hf.2 (j+1) h _ (by simpa only [Nat.mul_succ] using physical_transitK_adjoint_degree ν g ε ha.1)

omit hν hg hε in
theorem physical_trial_residual_degree {k : ℕ} {p : Phase n M → ℝ} (hp : Pol (2*k) p) :
    Pol (2*(k+1)) (transitTrialResidual ν g ε p) := by
  have hb (j : ℕ) : Pol (2*(j+1)) transitSource := by
    induction j with
    | zero => exact transit_source_polynomial
    | succ j ih => simpa only [Nat.mul_succ] using ih.pad
  exact (hb k).add (by simpa only [Nat.mul_succ] using (physical_generator_degree ν g ε 0 hp).scale (n:ℝ))

omit hν hg hε in
/-- The full unprojected residual has zero pairing with every grade above
the final reachable grade, even on the anharmonic Gibbs slab. -/
theorem physical_trial_residual_no_higher_grade {k j : ℕ} {p a : Phase n M → ℝ}
    (hp : Pol (2*k) p) (ha : GibbsEvenGrade ν g ε j a) (hj : k+1<j) :
    (∫ x,a x*transitTrialResidual ν g ε p x ∂G)=0 :=
  ha.2 _ hj _ (physical_trial_residual_degree hp)

end
end SlabHeat3D
