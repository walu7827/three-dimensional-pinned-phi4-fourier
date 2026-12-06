import SlabHeat3D.FactorialGram
import SlabHeat3D.DegreeDirectSum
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

def chartExponent (ν g C : ℝ) := 1+2*forwardCost ν g+C

include hg in
theorem chart_growth (ν C : ℝ) (L : ℕ) :
    ((L:ℝ)+1)*(forwardCost ν g^L*(Real.exp (C*((L:ℝ)+1)^2)*forwardCost ν g^L))≤
      Real.exp (chartExponent ν g C*((L:ℝ)+1)^2) := by
  let D := forwardCost ν g
  let N := ((L:ℝ)+1)^2
  have h1 : 1≤D := forward_cost_one hg
  have h0 : 0≤D := zero_le_one.trans h1
  have hl : (L:ℝ)+1≤N := by unfold N; nlinarith [sq_nonneg (L:ℝ)]
  have e : (L:ℝ)+1≤Real.exp N :=
    hl.trans (by linarith only [Real.add_one_le_exp N])
  have b : D^L≤Real.exp (D*N) := by
    have u : D≤Real.exp D := by linarith only [Real.add_one_le_exp D]
    refine (pow_le_pow_left₀ h0 u L).trans ?_
    rw [←Real.exp_nat_mul,Real.exp_le_exp,mul_comm (L:ℝ)]
    exact mul_le_mul_of_nonneg_left (by linarith only [hl]) h0
  calc
    _≤Real.exp N*(Real.exp (D*N)*(Real.exp (C*N)*Real.exp (D*N))) :=
      mul_le_mul e (mul_le_mul b (mul_le_mul_of_nonneg_left b (Real.exp_pos _).le)
        (mul_nonneg (Real.exp_pos _).le (pow_nonneg h0 _)) (Real.exp_pos _).le)
        (mul_nonneg (pow_nonneg h0 _) (mul_nonneg (Real.exp_pos _).le (pow_nonneg h0 _)))
        (Real.exp_pos _).le
    _=_ := by
      rw [←Real.exp_add,←Real.exp_add,←Real.exp_add]
      congr 1
      unfold chartExponent D N
      ring

/-- All labelled arrays of degrees zero through L. Bounds on this
space apply in particular to its symmetric coefficient subspace. -/
abbrev DegreeIndex (X : Type*) (L : ℕ) := Σ k : Fin (L+1),Fin k.val → X

def chartDirect (B : Matrix I I ℝ) (A : ∀ k l : ℕ,(Fin k → J) → (Fin l → J) → ℝ)
    (a d : DegreeIndex J L) := chartBlock B (A a.1.val d.1.val) a.2 d.2

theorem chart_direct_bound (A : ∀ k l : ℕ,(Fin k → J) → (Fin l → J) → ℝ)
    {w C : ℝ} (hw : 0≤w)
    (ha : ∀ k≤L,∀ l≤L,ArrayOperatorBound (A k l) (w*Real.exp (C*((L:ℝ)+1)^2))) :
    ArrayOperatorBound (chartDirect (L:=L) U A)
      (w*Real.exp (chartExponent ν g C*((L:ℝ)+1)^2)) := by
  let D := forwardCost ν g
  let E := Real.exp (C*((L:ℝ)+1)^2)
  have h1 : 1≤D := forward_cost_one hg
  have h0 : 0≤D := zero_le_one.trans h1
  have ep : 0≤E := (Real.exp_pos _).le
  have block (i j : Fin (L+1)) :
      ArrayOperatorBound (chartBlock U (A i.val j.val)) (D^L*(w*E*D^L)) := by
    have hi : i.val≤L := Nat.le_of_lt_succ i.isLt
    have hj : j.val≤L := Nat.le_of_lt_succ j.isLt
    have a := chart_block_bound hν hg he hs (mul_nonneg hw ep) (ha _ hi _ hj)
    exact array_bound_mono a
      (mul_nonneg (pow_nonneg h0 _) (mul_nonneg (mul_nonneg hw ep) (pow_nonneg h0 _)))
      (mul_le_mul (pow_le_pow_right₀ h1 hi)
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 hj) (mul_nonneg hw ep))
        (mul_nonneg (mul_nonneg hw ep) (pow_nonneg h0 _)) (pow_nonneg h0 _))
  have b := degree_direct_sum (chartDirect (L:=L) U A) block
  apply array_bound_mono b (by positivity)
  rw [Fintype.card_fin,Nat.cast_add,Nat.cast_one]
  exact le_trans (le_of_eq (by unfold D E; ring))
    (mul_le_mul_of_nonneg_left (chart_growth hg ν C L) hw)

end
end SlabHeat3D
