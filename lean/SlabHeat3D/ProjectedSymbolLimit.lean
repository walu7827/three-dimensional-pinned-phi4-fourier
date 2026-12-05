import SlabHeat3D.PacketApproximation
namespace SlabHeat3D
open Finset MeasureTheory Set Filter Fin.CommRing PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate SchwartzMap
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "N" => Fin (n+1)

/-- Positive branch of the actual comparison polynomial. Its negative
branch is evaluated at all three reversed momenta. -/
def comparisonClass (T : ScalarPolynomialData) := polynomialClass (oddPolynomial T.terms)

theorem comparison_class_eq (T : ScalarPolynomialData) :
    comparisonClass T=oddClass (polynomialInput T) := by
  unfold comparisonClass polynomialInput polynomialClass
  rw [←odd_class_eq]
  apply congrArg symbolClass
  exact ContinuousMap.ext (congrFun (odd_polynomial_value T.terms))

theorem comparison_branches (T : ScalarPolynomialData) :
    ∀ᵐ q ∂frameLaw,∀ i j,
      slabSymbol (branchPolynomial (oddPolynomial T.terms)) (framePoint q) i j=
        ∑ s,(if s then comparisonClass T q else reverseClass (comparisonClass T) q)*
          energyPolar s i*conj (energyPolar s j) := by
  let a : C(PacketPoint,ℂ) :=
    ⟨scalarPolynomial (oddPolynomial T.terms),scalar_polynomial_cont _⟩
  change ∀ᵐ q ∂frameLaw,∀ i j,_=∑ s,(if s then symbolClass a q else reverseClass (symbolClass a) q)*
    energyPolar s i*conj (energyPolar s j)
  filter_upwards [symbol_class_ae a,reverse_class_ae a] with q p r
  intro i j
  rw [branch_polynomial_symbol,p,r]
  rfl

variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
variable (g : 𝓢(ℝ, ℂ)) (hg : (∫ x,‖g x‖^2)=1) (hm : Tendsto m atTop atTop)
include hg hm

/-- R12 §5 before (106), in the order of R6 (51). One sequence
approximates both expected branches in L² and the full projected Hessian
in normalized HS. No smoothness or endpoint matching is required. -/
theorem projected_symbol_limit (a : SymbolSpace) :
    ∃ T : ℕ → ScalarPolynomialData,
      Tendsto (fun j => polynomialInput (T j)) atTop (𝓝 a) ∧
      Tendsto (fun j => comparisonClass (T j)) atTop (𝓝 (oddClass a)) ∧
      Tendsto (fun j => reverseClass (comparisonClass (T j))) atTop (𝓝 (reverseClass (oddClass a))) ∧
      Tendsto (fun j => limsup (fun n =>
        hsDistance (packetHessianL2 (M:=m n) (wrappedWindow g n) a)
          (oddTranslation (T j))) atTop) atTop (𝓝 0) := by
  obtain ⟨T,h⟩ := polynomial_approximation a
  have p : Tendsto (fun j => comparisonClass (T j)) atTop (𝓝 (oddClass a)) := by
    simp_rw [comparison_class_eq]
    exact (odd_class_cont.tendsto a).comp h
  exact ⟨T,h,p,(reverseClass.continuous.tendsto _).comp p,packet_L2_limit g hg hm a T h⟩

end
end SlabHeat3D
