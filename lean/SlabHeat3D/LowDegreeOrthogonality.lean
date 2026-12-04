import SlabHeat3D.LowDegreeCoefficients
import SlabHeat3D.DegreeEvaluation
namespace SlabHeat3D
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false

open scoped Matrix
variable {n M : ℕ} [NeZero M] {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
    (hs : 3*ε<ν^4) {h : ℝ} (hh : h ∈ Set.Icc (0:ℝ) 1)
local notation "J" => SlabCoord (Site n M)
local notation "v" => hartreeProfile n M hν hg he hs
local notation "μ" => staticLaw ν g ε v h
local notation "I" => Site n M
local notation "U" => hartreeEnergyRoot n M hν hg he hs
local notation "H" => physicalHartree n M hν hg he hs
variable {k l L : ℕ}
local notation "ρ" => referenceGibbs U
local notation "γ" => gibbs n M ν g ε
local notation "T" => DegreeIndex J L
local notation "R" => Real.exp (chartExponent ν g (variationExponent ν g)*((L:ℝ)+1)^2)
local notation "Ph" => Phase n M
local notation "TG" => Function.HasTemperateGrowth

local notation "D" => Real.exp (chartExponent ν g (variationExponent ν g)*((k:ℝ)+1)^2)
local notation "F" => lowGramColumn (L:=L) hν hg he hs
local notation "G" => actualDegreeGram (n:=n) (M:=M) (L:=L) hν hg he hs

/-- A complex combination of the actual factorial-normalized Appell polynomials. -/
def appellCombination {X : Type*} [Fintype X] (B : Matrix I I ℝ) (m : Measure Ph)
    (p : X ↪ T) (y : X → ℂ) (x : Ph) : ℂ :=
  ∑ d,(normalizedAppell B m (p d) x:ℂ)*y d

theorem appell_combination_row {X : Type*} [Fintype X] (a : T) (p : X ↪ T) (y : X → ℂ) :
    Integrable (fun x => (normalizedAppell U γ a x:ℂ)*appellCombination U γ p y x) γ ∧
    (∫ x,(normalizedAppell U γ a x:ℂ)*appellCombination U γ p y x ∂γ)=
      ∑ d,(degreeGram U γ a (p d):ℂ)*y d := by
  have pair (d : X) := normalized_appell_integral hν hg he hs
    (show (1:ℝ) ∈ Set.Icc 0 1 by simp) a (p d)
  simp only [static_law_actual] at pair
  have hi (d : X) := (pair d).1.ofReal.mul_const (y d)
  simp only [appellCombination,mul_sum,←mul_assoc,←Complex.ofReal_mul]
  refine ⟨integrable_finset_sum univ (fun d _ => hi d),?_⟩
  refine (integral_finset_sum univ (fun d _ => hi d)).trans ?_
  refine sum_congr rfl (fun d _ => ?_)
  rw [integral_mul_const]
  apply congrArg (· * y d)
  exact (integral_complex_ofReal (f:=fun x => normalizedAppell U γ a x*
    normalizedAppell U γ (p d) x)).trans (congrArg Complex.ofReal (pair d).2)

/-- Test the residual against each real basis polynomial in the lower
Appell family. This uses the actual Gibbs law at the interacting endpoint. -/
def lowAppellOrthogonal (hl : L<k) (y : (Fin k → J) → ℂ) (z : symmetricDegrees J L) : Prop :=
  ∀ a : T,(∫ x,(normalizedAppell U γ a x:ℂ)*
    (appellCombination U γ (topColumns J k) y x-
      appellCombination U γ (principalRows J hl.le) z.val x) ∂γ)=0

theorem low_appell_normal_equations (hl : L<k) (y : (Fin k → J) → ℂ)
    (z : symmetricDegrees J L) :
    lowAppellOrthogonal hν hg he hs hl y z ↔ G z=F y := by
  have row (a : T) :
      (∫ x,(normalizedAppell U γ a x:ℂ)*
        (appellCombination U γ (topColumns J k) y x-
          appellCombination U γ (principalRows J hl.le) z.val x) ∂γ)=
        (F y).val a-(G z).val a := by
    let p := principalRows J hl.le
    have b := appell_combination_row hν hg he hs (p a) (topColumns J k) y
    have c := appell_combination_row hν hg he hs (p a) p z.val
    change (∫ x,(normalizedAppell U γ (p a) x:ℂ)*(_-_) ∂γ)=_
    simp only [mul_sub]
    rw [integral_sub b.1 c.1,b.2,c.2]
    rfl
  unfold lowAppellOrthogonal
  simp_rw [row,sub_eq_zero]
  exact ⟨fun e => Subtype.ext (funext e).symm,fun e => by rw [e]; exact fun _ => rfl⟩

/-- One projection against all lower Appell tests in the original measure.
The separate identification of their span with the polynomial filtration
is needed to identify the result with O_k in (173). -/
theorem low_appell_projection {b : ℕ} {C : ℝ} (hl : L<k) (hb : k≤b)
    (hc : max 0 (degreeExponent ν g)≤C)
    (small : ε*Real.exp (C*((b:ℝ)+1)^4)≤1/10)
    (y : (Fin k → J) → ℂ) (hy : ∀ p t,y (slotPerm p t)=y t) :
    ∃ z : symmetricDegrees J L,lowAppellOrthogonal hν hg he hs hl y z ∧
      (∀ w,lowAppellOrthogonal hν hg he hs hl y w → w=z) ∧
      (∑ a,‖z.val a‖^2)≤(2*ε*D)^2*∑ d,‖y d‖^2 := by
  simp_rw [low_appell_normal_equations]
  exact low_gram_coefficients hν hg he hs hl hb hc small y hy

end
end SlabHeat3D
