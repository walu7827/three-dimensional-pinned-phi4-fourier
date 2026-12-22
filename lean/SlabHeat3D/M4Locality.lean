import SlabHeat3D.Local215Roots
import SlabHeat3D.SlabExponentialSum
import SlabHeat3D.FourLegFactorization

/-!
# M4: exponential locality of the one-leg propagation (input of le:gr-cost)

growing.tex, le:gr-cost, proof: "the exponential locality of the one-leg
propagation gives `|U(t)_{x,x+z}|≤Ce^{Ct-c|z|}`".

Abstractly (`exp_entry_le`): if the weighted row sums of `A` satisfy
`∑_j|A_{ij}|e^{μd(i,j)}≤κ` for a metric `d`, then the same holds for `A^k` with
`κ^k`, and `|(e^{sA})_{ij}|≤e^{sκ}e^{-μd(i,j)}` for `s≥0`. On the slab, the
entries of `C^T` are bounded by `Le^{-t·dist}` (`roots_decay215`, uniform in
`n,M,ε`) plus the friction on the diagonal, and `∑_je^{-t'dist(i,j)}≤(2(1+1/t'))^3`
(`slab_exponential_sum`); with `μ=t/2` this gives `flow_locality`.
-/

namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false

section abstract
variable {X : Type*} [Fintype X] [DecidableEq X] (d : X → X → ℝ)
  (hd0 : ∀ i,d i i=0) (htri : ∀ i j k,d i k ≤ d i j+d j k) {μ : ℝ} (hμ : 0 ≤ μ)

include hd0 htri hμ in
/-- Weighted row sums are submultiplicative along powers. -/
theorem pow_row_le (A : Matrix X X ℝ) {κ : ℝ} (hκ : 0 ≤ κ)
    (hA : ∀ i,∑ j,abs (A i j)*Real.exp (μ*d i j) ≤ κ) :
    ∀ (k : ℕ) i,∑ j,abs ((A^k) i j)*Real.exp (μ*d i j) ≤ κ^k := by
  intro k
  induction k with
  | zero =>
    intro i
    simp only [pow_zero,one_apply]
    rw [Finset.sum_eq_single i (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
    simp [hd0]
  | succ k ih =>
    intro i
    have hstep : ∀ j,abs ((A^(k+1)) i j)*Real.exp (μ*d i j) ≤
        ∑ l,(abs (A i l)*Real.exp (μ*d i l))*(abs ((A^k) l j)*Real.exp (μ*d l j)) := by
      intro j
      rw [pow_succ',mul_apply]
      refine (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) (Real.exp_pos _).le).trans ?_
      rw [sum_mul]
      refine sum_le_sum fun l _ => ?_
      rw [abs_mul]
      have e : Real.exp (μ*d i j) ≤ Real.exp (μ*d i l)*Real.exp (μ*d l j) := by
        rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
        have := htri i l j; nlinarith
      calc abs (A i l)*abs ((A^k) l j)*Real.exp (μ*d i j)
          ≤ abs (A i l)*abs ((A^k) l j)*(Real.exp (μ*d i l)*Real.exp (μ*d l j)) :=
            mul_le_mul_of_nonneg_left e (by positivity)
        _ = _ := by ring
    calc ∑ j,abs ((A^(k+1)) i j)*Real.exp (μ*d i j)
        ≤ ∑ j,∑ l,(abs (A i l)*Real.exp (μ*d i l))*(abs ((A^k) l j)*Real.exp (μ*d l j)) := sum_le_sum fun j _ => hstep j
      _ = ∑ l,(abs (A i l)*Real.exp (μ*d i l))*∑ j,abs ((A^k) l j)*Real.exp (μ*d l j) := by
          rw [sum_comm]; simp only [mul_sum]
      _ ≤ ∑ l,(abs (A i l)*Real.exp (μ*d i l))*κ^k :=
          sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (ih l) (by positivity)
      _ = (∑ l,abs (A i l)*Real.exp (μ*d i l))*κ^k := by rw [sum_mul]
      _ ≤ κ*κ^k := mul_le_mul_of_nonneg_right (hA i) (by positivity)
      _ = κ^(k+1) := by ring

include hd0 htri hμ in
theorem pow_entry_le (A : Matrix X X ℝ) {κ : ℝ} (hκ : 0 ≤ κ)
    (hA : ∀ i,∑ j,abs (A i j)*Real.exp (μ*d i j) ≤ κ) (k : ℕ) (i j : X) :
    |(A^k) i j| ≤ κ^k*Real.exp (-(μ*d i j)) := by
  have h := pow_row_le d hd0 htri hμ A hκ hA k i
  have h1 : abs ((A^k) i j)*Real.exp (μ*d i j) ≤ κ^k :=
    (single_le_sum (f:=fun j => abs ((A^k) i j)*Real.exp (μ*d i j)) (fun _ _ => by positivity)
      (mem_univ j)).trans h
  rw [Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _)]
  exact h1

theorem clm_pow_apply (A : Matrix X X ℝ) (k : ℕ) (v : X → ℝ) :
    ((A.mulVecLin.toContinuousLinearMap)^k) v=(A^k) *ᵥ v := by
  induction k generalizing v with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',ContinuousLinearMap.mul_apply,ih,pow_succ',← mulVec_mulVec]
    rfl

include hd0 htri hμ in
/-- **Exponential locality of `e^{sA}`**: `|(e^{sA})_{ij}|≤e^{sκ}e^{-μd(i,j)}`. -/
theorem exp_entry_le (A : Matrix X X ℝ) {κ : ℝ} (hκ : 0 ≤ κ)
    (hA : ∀ i,∑ j,abs (A i j)*Real.exp (μ*d i j) ≤ κ) {s : ℝ} (hs : 0 ≤ s) (i j : X) :
    |(NormedSpace.exp (s • A.mulVecLin.toContinuousLinearMap) (Pi.single j 1)) i| ≤
      Real.exp (s*κ)*Real.exp (-(μ*d i j)) := by
  set T := s • A.mulVecLin.toContinuousLinearMap
  have hsum := NormedSpace.expSeries_summable' (𝕂:=ℝ) T
  have e : NormedSpace.exp T=∑' n : ℕ,((n.factorial:ℝ)⁻¹) • T^n := by
    rw [NormedSpace.exp_eq_tsum ℝ]
  set φ : ((X → ℝ) →L[ℝ] (X → ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.apply ℝ (X → ℝ) (Pi.single j (1:ℝ)))
  have h1 : (NormedSpace.exp T (Pi.single j 1)) i=φ (NormedSpace.exp T) := rfl
  rw [h1,e,φ.map_tsum hsum]
  have hφ : ∀ k : ℕ,φ (((k.factorial:ℝ)⁻¹) • T^k)=(((k.factorial:ℝ)⁻¹ • T^k) (Pi.single j (1:ℝ))) i := fun _ => rfl
  simp only [hφ]
  have term : ∀ k : ℕ,(((k.factorial:ℝ)⁻¹ • T^k) (Pi.single j (1:ℝ))) i=
      (k.factorial:ℝ)⁻¹*s^k*(A^k) i j := by
    intro k
    simp only [T,smul_pow,ContinuousLinearMap.smul_apply,clm_pow_apply,Pi.smul_apply,smul_eq_mul,
      mulVec_single_one]
    rw [Matrix.col_apply] <;> try rfl
    ring
  simp only [term]
  set b : ℕ → ℝ := fun k => (s*κ)^k/k.factorial*Real.exp (-(μ*d i j))
  have hb : Summable b := (Real.summable_pow_div_factorial (s*κ)).mul_right _
  have hle : ∀ k : ℕ,‖(k.factorial:ℝ)⁻¹*s^k*(A^k) i j‖ ≤ b k := by
    intro k
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)]
    have := pow_entry_le d hd0 htri hμ A hκ hA k i j
    calc (k.factorial:ℝ)⁻¹*s^k*|(A^k) i j| ≤ (k.factorial:ℝ)⁻¹*s^k*(κ^k*Real.exp (-(μ*d i j))) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = b k := by simp only [b]; rw [mul_pow]; ring
  have hn : Summable fun k : ℕ => ‖(k.factorial:ℝ)⁻¹*s^k*(A^k) i j‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hb
  calc |∑' k : ℕ,(k.factorial:ℝ)⁻¹*s^k*(A^k) i j|
      = ‖∑' k : ℕ,(k.factorial:ℝ)⁻¹*s^k*(A^k) i j‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' k : ℕ,‖(k.factorial:ℝ)⁻¹*s^k*(A^k) i j‖ := norm_tsum_le_tsum_norm hn
    _ ≤ ∑' k,b k := hn.tsum_le_tsum hle hb
    _ = Real.exp (s*κ)*Real.exp (-(μ*d i j)) := by
        simp only [b]
        rw [tsum_mul_right,Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum_div]

end abstract

/-! ### On the slab -/

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

/-- The site of an energy coordinate. -/
def coordSite : J → I := Sum.elim id id

/-- The distance between energy coordinates: that of their sites. -/
def coordDist (a b : J) : ℝ := slabDistance (coordSite a) (coordSite b)

omit [NeZero M] in
theorem coordDist_self (a : J) : coordDist a a=0 := slab_distance_self _

omit [NeZero M] in
theorem coordDist_tri (a b c : J) : coordDist a c ≤ coordDist a b+coordDist b c :=
  slab_distance_triangle _ _ _

theorem friction_le_two (s : I) : 0 ≤ friction s ∧ friction s ≤ 2 := by
  unfold friction; constructor <;> split_ifs <;> norm_num

theorem coord_exponential_sum (a : J) {t : ℝ} (ht : 0<t) :
    ∑ b,Real.exp (-t*coordDist a b) ≤ 2*(2*(1+1/t))^3 := by
  rw [Fintype.sum_sum_type]
  have h := slab_exponential_sum (n:=n) (M:=M) (coordSite a) ht
  simp only [coordDist,coordSite,Sum.elim_inl,Sum.elim_inr,id] at h ⊢
  linarith

omit [NeZero M] in
/-- **Exponential locality of the one-leg propagation**, uniformly in the
slab dimensions and the coupling: `|(U(τ))_{bc}|≤e^{κτ}e^{-μ·dist(b,c)}`. -/
theorem flow_locality {ν : ℝ} (hν : 0<ν) :
    ∃ κ μ : ℝ,0 ≤ κ ∧ 0<μ ∧ ∀ (n M : ℕ) [NeZero M] {ε : ℝ} (hε : 0≤ε) (hs : 3*ε<ν^4)
      {τ : ℝ},0 ≤ τ → ∀ b c : SlabCoord (Site n M),
      |(oneCoefficientFlow (hartreeEnergyRoot n M hν zero_le_one hε hs) τ (Pi.single c 1)) b| ≤
        Real.exp (τ*κ)*Real.exp (-(μ*coordDist b c)) := by
  obtain ⟨t,ht,L,hL,hdec⟩ := EulerSum.roots_decay215 hν
  set S := 2*(2*(1+1/(t/2)))^3
  refine ⟨L*S+2,t/2,by positivity,by positivity,?_⟩
  intro n M _ ε hε hs τ hτ b c
  set U := hartreeEnergyRoot n M hν zero_le_one hε hs
  set A := (energyDriftMatrix U)ᵀ
  have hent : ∀ a e : SlabCoord (Site n M),|A a e| ≤ L*Real.exp (-t*coordDist a e)+(if a=e then 2 else 0) := by
    intro a e
    have hU : ∀ i k : Site n M,|U i k| ≤ L*Real.exp (-t*slabDistance i k) := fun i k => (hdec n M hε hs i k).1
    have hsym : ∀ i k : Site n M,slabDistance i k=slabDistance k i := fun i k => by
      unfold slabDistance; rw [slab_steps_symm]
    cases a with
    | inl i => cases e with
      | inl k => simp [A,energyDriftMatrix,transpose_apply]; positivity
      | inr k =>
        simp only [A,energyDriftMatrix,transpose_apply,fromBlocks_apply₂₁,neg_apply,abs_neg,coordDist,coordSite,
          Sum.elim_inl,Sum.elim_inr,id,reduceCtorEq,if_false,add_zero]
        rw [hsym]; exact hU k i
    | inr i => cases e with
      | inl k =>
        simp only [A,energyDriftMatrix,transpose_apply,fromBlocks_apply₁₂,coordDist,coordSite,
          Sum.elim_inl,Sum.elim_inr,id,reduceCtorEq,if_false,add_zero]
        rw [hsym]; exact hU k i
      | inr k =>
        have hA : A (Sum.inr i) (Sum.inr k)=-(diagonal (friction (n:=n) (M:=M))) k i := rfl
        have h0 : 0 ≤ L*Real.exp (-t*coordDist (Sum.inr i : SlabCoord (Site n M)) (Sum.inr k)) := by positivity
        rw [hA]
        by_cases h : i=k
        · subst h
          simp only [neg_apply,diagonal_apply_eq,abs_neg,if_true]
          rw [abs_of_nonneg (friction_le_two _).1]
          linarith [(friction_le_two (n:=n) (M:=M) i).2]
        · have hne : (Sum.inr i : SlabCoord (Site n M)) ≠ Sum.inr k := fun e => h (Sum.inr_injective e)
          rw [diagonal_apply_ne _ (Ne.symm h),if_neg hne]
          simpa using h0
  have hrow : ∀ a,∑ e,abs (A a e)*Real.exp (t/2*coordDist a e) ≤ L*S+2 := by
    intro a
    calc ∑ e,abs (A a e)*Real.exp (t/2*coordDist a e)
        ≤ ∑ e,(L*Real.exp (-(t/2)*coordDist a e)+(if a=e then 2 else 0)) := by
          refine sum_le_sum fun e _ => ?_
          refine (mul_le_mul_of_nonneg_right (hent a e) (Real.exp_pos _).le).trans (le_of_eq ?_)
          rw [add_mul,mul_assoc,← Real.exp_add]
          congr 1
          · congr 2; ring
          · split_ifs with h
            · subst h; simp [coordDist_self]
            · simp
      _ = L*∑ e,Real.exp (-(t/2)*coordDist a e)+2 := by
          rw [sum_add_distrib,← mul_sum]; simp
      _ ≤ L*S+2 := by
          have := mul_le_mul_of_nonneg_left (coord_exponential_sum (n:=n) (M:=M) a (show 0<t/2 by positivity)) hL.le
          simp only [S]; linarith
  exact exp_entry_le coordDist coordDist_self coordDist_tri (by positivity) A (by positivity) hrow hτ b c

end

end SlabHeat3D
