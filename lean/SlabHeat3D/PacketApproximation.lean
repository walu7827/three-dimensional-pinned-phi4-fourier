import SlabHeat3D.PacketExtension
namespace SlabHeat3D
open Finset MeasureTheory Set Filter Fin.CommRing PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate SchwartzMap
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "N" => Fin (n+1)

def hsDistance (A D : J → J → ℂ) := Real.sqrt (normalizedHSSq (fun i j => A i j-D i j))

theorem hs_distance_formula (A D : J → J → ℂ) :
    hsDistance A D=(Real.sqrt (slabVolume n M))⁻¹*cLength (hsEntries (fun i j => A i j-D i j)) := by
  rw [hsDistance,normalizedHSSq,←hs_entries_mass,Real.sqrt_div (c_mass_nonneg _),div_eq_inv_mul]
  rfl

theorem hs_distance_triangle (A B D : J → J → ℂ) :
    hsDistance A D≤hsDistance A B+hsDistance B D := by
  rw [hs_distance_formula,hs_distance_formula,hs_distance_formula,←mul_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have e : hsEntries (fun i j => A i j-D i j)=
      hsEntries (fun i j => A i j-B i j)+hsEntries (fun i j => B i j-D i j) := by
    funext p
    simp [hsEntries]
  rw [e]
  exact coeff_add _ _

/-- The actual finite translation comparison used after (106) for (113). -/
def oddTranslation (T : ScalarPolynomialData) : J → J → ℂ :=
  slabQuantize (branchPolynomial (oddPolynomial T.terms))

theorem odd_translation_symbol (T : ScalarPolynomialData) (x : PacketPoint) :
    slabSymbol (branchPolynomial (oddPolynomial T.terms)) x=
      branchMatrix (oddSymbol (scalarPolynomial T.terms)) x := by
  rw [branch_polynomial_symbol,odd_polynomial_value]

theorem packet_approximation_bound {u : N → ℂ} (hu : cMass u=1)
    (a : SymbolSpace) (T : ScalarPolynomialData) :
    hsDistance (packetHessianL2 (M:=M) u a) (oddTranslation T)≤
      Real.sqrt 2*‖a-polynomialInput T‖+
      hsDistance (packetHessian u (oddSymbol (scalarPolynomial T.terms))) (oddTranslation (M:=M) T) := by
  refine (hs_distance_triangle _ (packetHessianL2 u (polynomialInput T)) _).trans ?_
  have h := Real.sqrt_le_sqrt (packet_L2_difference (M:=M) hu a (polynomialInput T))
  rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤2),Real.sqrt_sq (norm_nonneg _)] at h
  refine add_le_add h (le_of_eq ?_)
  unfold polynomialInput polynomialClass
  rw [packet_L2_continuous_input hu]
  rfl

/-- Record boundedness before using real limsup, which otherwise has
a default value for an unbounded sequence. -/
private theorem limsup_between {u v : ℕ → ℝ} {b : ℝ} (p : ∀ n,0≤u n)
    (h : u ≤ᶠ[atTop] v) (t : Tendsto v atTop (𝓝 b)) :
    0≤limsup u atTop ∧ limsup u atTop≤b := by
  have k : ∀ᶠ n in atTop,u n≤b+1 :=
    h.trans (t.eventually_le_const (by linarith))
  have l := isCoboundedUnder_le_of_eventually_le atTop (Eventually.of_forall p)
  refine ⟨le_limsup_of_le (isBoundedUnder_of_eventually_le k) ?_,
    (limsup_le_limsup h l t.isBoundedUnder_le).trans_eq t.limsup_eq⟩
  intro c hc
  obtain ⟨n,hn⟩ := hc.exists
  exact (p n).trans hn

variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
variable (g : 𝓢(ℝ, ℂ)) (hg : (∫ x,‖g x‖^2)=1) (hm : Tendsto m atTop atTop)
include hg hm

theorem packet_replacement_limit (a : SymbolSpace) (T : ℕ → ScalarPolynomialData)
    (hT : Tendsto (fun j => polynomialInput (T j)) atTop (𝓝 a))
    (F : ℕ → ℕ → ℝ) (p : ∀ j n,0≤F j n) {C : ℝ} (cp : 0≤C)
    (bound : ∀ j,∀ᶠ n in atTop,F j n≤C*
      hsDistance (packetHessianL2 (M:=m n) (wrappedWindow g n) a) (oddTranslation (T j))) :
    Tendsto (fun j => limsup (F j) atTop) atTop (𝓝 0) := by
  have h (j : ℕ) : 0≤limsup (F j) atTop ∧
      limsup (F j) atTop≤C*(Real.sqrt 2*‖a-polynomialInput (T j)‖) := by
    have s := (odd_polynomial_limit g hg hm (T j).terms).sqrt
    have r := (s.const_add (Real.sqrt 2*‖a-polynomialInput (T j)‖)).const_mul C
    rw [Real.sqrt_zero,add_zero] at r
    apply limsup_between (p j) _ r
    filter_upwards [bound j,wrapped_unit g hg] with n b u
    exact b.trans (mul_le_mul_of_nonneg_left (packet_approximation_bound u a (T j)) cp)
  have v := (((hT.const_sub a).norm.const_mul (Real.sqrt 2)).const_mul C)
  rw [sub_self,norm_zero,mul_zero,mul_zero] at v
  exact squeeze_zero (fun j => (h j).1) (fun j => (h j).2) v

theorem packet_L2_limit (a : SymbolSpace) (T : ℕ → ScalarPolynomialData)
    (hT : Tendsto (fun j => polynomialInput (T j)) atTop (𝓝 a)) :
    Tendsto (fun j => limsup (fun n =>
      hsDistance (packetHessianL2 (M:=m n) (wrappedWindow g n) a)
        (oddTranslation (T j))) atTop) atTop (𝓝 0) := by
  apply packet_replacement_limit g hg hm a T hT _ (fun _ _ => Real.sqrt_nonneg _) zero_le_one
  exact fun _ => Eventually.of_forall fun _ => le_of_eq (one_mul _).symm

end
end SlabHeat3D
