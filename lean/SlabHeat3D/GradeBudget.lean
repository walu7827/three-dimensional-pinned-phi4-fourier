import SlabHeat3D.ProjectedGramBounds
namespace SlabHeat3D
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false

open scoped Matrix ComplexConjugate
variable {n M : ℕ} [NeZero M] {k l L : ℕ}
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Ph" => Phase n M
local notation "T" => DegreeIndex J L
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
    (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg he hs
local notation "γ" => gibbs n M ν g ε
local notation "D" => Real.exp (chartExponent ν g (variationExponent ν g)*((L:ℝ)+1)^2)

local notation "E" => Real.exp (chartExponent ν g (variationExponent ν g)*(((L+1:ℕ):ℝ)+1)^2)
local notation "V" => slabVolume n M

local notation "X" => Fin (L+1) → J
local notation "Z" => symmetricDegrees J L
local notation "P" => principalRows J (Nat.le_succ L)
local notation "Q" => topColumns J (L+1)
local notation "F" => lowGramColumn (n:=n) (M:=M) (L:=L) (k:=L+1) hν hg he hs
local notation "G" => actualDegreeGram (n:=n) (M:=M) (L:=L) hν hg he hs
local notation "ρ" => referenceGibbs U

/-- One constant for the star norm, the orthogonal Gram perturbation
and the remaining Taylor error, before identifying the insertion. -/
theorem grade_common_cost (ν g : ℝ) {j b : ℕ} {C : ℝ} (hb : j≤b)
    (hc : 2*gradeExponent ν g≤C) :
    let e := Real.exp (chartExponent ν g (variationExponent ν g)*((j:ℝ)+1)^2)
    let r := Real.exp (C*((b:ℝ)+1)^4)
    Real.exp (gradeExponent ν g*((j:ℝ)+1)^2)≤r ∧ 2*e≤r ∧ 2*(e+2*e^2)≤r := by
  let t := ((j:ℝ)+1)^2
  let d := max 0 (degreeExponent ν g)
  let a := Real.exp (d*t)
  have ht : 1≤t := by unfold t; nlinarith [Nat.cast_nonneg (α:=ℝ) j]
  have dt : 0≤d := le_max_left _ _
  have dp : 0≤gradeExponent ν g := add_nonneg dt (by norm_num)
  have cp : 0≤C := (by linarith : 0≤2*gradeExponent ν g).trans hc
  have ap : 1≤a := Real.one_le_exp (mul_nonneg dt (by linarith))
  have ed : chartExponent ν g (variationExponent ν g)≤d :=
    (le_max_right _ _).trans (le_max_right _ _)
  have ea := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ed (show 0≤t by linarith))
  have tb : t≤((b:ℝ)+1)^4 := by
    calc
      _ ≤ ((b:ℝ)+1)^2 := by unfold t; gcongr
      _ ≤ _ := pow_le_pow_right₀ (by simp) (by decide)
  have r := Real.exp_le_exp.mpr (mul_le_mul hc tb (by linarith) cp)
  have big : 6*a^2≤Real.exp (2*gradeExponent ν g*t) := by
    have six : (6:ℝ)≤Real.exp (8*t) := by linarith [Real.add_one_le_exp (8*t)]
    refine (mul_le_mul_of_nonneg_right six (sq_nonneg _)).trans_eq ?_
    unfold a
    rw [←Real.exp_nat_mul,←Real.exp_add]
    congr 1
    change 8*t+↑(2:ℕ)*(d*t)=2*(d+4)*t
    push_cast
    ring
  refine ⟨(Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith :
    gradeExponent ν g≤2*gradeExponent ν g) (show 0≤t by linarith))).trans r,?_,?_⟩
  · refine le_trans ?_ (big.trans r)
    change 2*Real.exp (chartExponent ν g (variationExponent ν g)*t)≤6*a^2
    change Real.exp (chartExponent ν g (variationExponent ν g)*t)≤a at ea
    nlinarith
  · refine le_trans ?_ (big.trans r)
    change 2*(Real.exp (chartExponent ν g (variationExponent ν g)*t)+2*Real.exp (chartExponent ν g (variationExponent ν g)*t)^2)≤6*a^2
    change Real.exp (chartExponent ν g (variationExponent ν g)*t)≤a at ea
    nlinarith [pow_le_pow_left₀ (Real.exp_pos _).le ea 2]

end
end SlabHeat3D
