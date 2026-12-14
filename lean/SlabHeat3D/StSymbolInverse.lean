import SlabHeat3D.StSymbolDecay
import SlabHeat3D.SlabGreenStep

/-! # M3, Lemma st-symbol: the exact stiffness is exponentially banded

Paper (proof of Lemma st-symbol): "In the norm of absolute row and column
sums with a small exponential weight, `Σ-K^{-1}=O(ε)`, so a Neumann series
around `K^{-1}` makes `Σ^{-1}` … exponentially banded."

With the Ward identity `H=K+εN_3H` (`exact_stiffness_ward`) the Neumann
series is the bound `‖H‖_w ≤ ‖K‖_w+ε‖N_3‖_w‖H‖_w` in the weighted
row-sum norm `‖A‖_w=max_iΣ_j|A_{ij}|e^{a·dist(i,j)}`, which is
submultiplicative by the triangle inequality. Here `a` is the decay rate
of `K^{-1}`; no rate is lost.
-/

namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
local notation "K" => hartreeMatrix ν g 0 (0 : Field n M)

/-- `Σ_j|A_{ij}|e^{a·dist(i,j)}`. -/
def absRow (a : ℝ) (A : Matrix (Site n M) (Site n M) ℝ) (i : Site n M) : ℝ :=
  ∑ j,|A i j| *Real.exp (a*slabDistance i j)

theorem absRow_nonneg (a : ℝ) (A : Matrix I I ℝ) (i : I) : 0 ≤ absRow a A i :=
  sum_nonneg fun j _ => by positivity

/-- Submultiplicativity. -/
theorem absRow_mul {a : ℝ} (ha : 0 ≤ a) (A B : Matrix I I ℝ) {W : ℝ} (hB : ∀ k,absRow a B k ≤ W) (i : I) :
    absRow a (A*B) i ≤ absRow a A i*W := by
  unfold absRow
  calc (∑ j,|(A*B) i j| *Real.exp (a*slabDistance i j))
      ≤ ∑ j,∑ k,(|A i k| *Real.exp (a*slabDistance i k))*(|B k j| *Real.exp (a*slabDistance k j)) := by
        refine sum_le_sum fun j _ => ?_
        rw [Matrix.mul_apply]
        refine (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
        rw [sum_mul]
        refine sum_le_sum fun k _ => ?_
        rw [abs_mul]
        have t := slab_distance_triangle i k j
        have : Real.exp (a*slabDistance i j) ≤ Real.exp (a*slabDistance i k)*Real.exp (a*slabDistance k j) := by
          rw [← Real.exp_add]; gcongr; nlinarith
        calc |A i k| *|B k j| *Real.exp (a*slabDistance i j)
            ≤ |A i k| *|B k j| *(Real.exp (a*slabDistance i k)*Real.exp (a*slabDistance k j)) := by gcongr
          _ = _ := by ring
    _ = ∑ k,(|A i k| *Real.exp (a*slabDistance i k))*absRow a B k := by
        rw [sum_comm]; refine sum_congr rfl fun k _ => ?_; rw [absRow,mul_sum]
    _ ≤ ∑ k,(|A i k| *Real.exp (a*slabDistance i k))*W :=
        sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hB k) (by positivity)
    _ = _ := by rw [← sum_mul]

include hν hg in
/-- `‖K‖_w ≤ ν²+6g+6ge^a`. -/
theorem stiffness_absRow {a : ℝ} (ha : 0 ≤ a) (i : I) :
    absRow a K i ≤ ν^2+6*g+6*g*Real.exp a := by
  have hv : ∀ j : I,(0:ℝ) ≤ (0 : Field n M) j := fun _ => le_rfl
  have L0 : greenDenom ν g 0 (0 : Field n M) i=ν^2+6*g := by simp [greenDenom]
  have Lp : 0<ν^2+6*g := by positivity
  have ent (j : I) : K i j=(ν^2+6*g)*((if i=j then 1 else 0)-greenStep ν g 0 (0 : Field n M) i j) := by
    rw [green_step_entry,L0]; field_simp; ring
  have T0 (j : I) := green_step_nonneg hν hg (le_refl (0:ℝ)) hv i j
  have Tw := green_step_weight hν hg (le_refl (0:ℝ)) hv a ha i
  unfold weightedRow at Tw
  have bd (j : I) : |K i j| *Real.exp (a*slabDistance i j) ≤
      (ν^2+6*g)*((if i=j then 1 else 0)+greenStep ν g 0 (0 : Field n M) i j*Real.exp (a*slabDistance i j)) := by
    rw [ent,abs_mul,abs_of_pos Lp,mul_assoc]
    gcongr
    split_ifs with h
    · subst h; simp only [slab_distance_self,mul_zero,Real.exp_zero,mul_one]
      have := T0 i
      calc |1-greenStep ν g 0 0 i i| ≤ |(1:ℝ)|+|greenStep ν g 0 0 i i| := abs_sub _ _
        _ = 1+greenStep ν g 0 0 i i := by rw [abs_one,abs_of_nonneg this]
    · rw [zero_sub,abs_neg,abs_of_nonneg (T0 j),zero_add]
  unfold absRow
  refine (sum_le_sum fun j _ => bd j).trans ?_
  rw [← mul_sum,sum_add_distrib,sum_ite_eq,if_pos (mem_univ _)]
  have : (ν^2+6*g)*(1+6*g/(ν^2+6*g)*Real.exp a)=ν^2+6*g+6*g*Real.exp a := by field_simp
  rw [← this]
  gcongr

include hν hg he in
/-- `‖N_3‖_w ≤ 3ν^{-2}C`. -/
theorem gibbsN3_absRow (i : I) :
    absRow (slabDecayRate ν g) (gibbsN3 n M ν g ε) i ≤ 3/ν^2*slabGreenBound ν g := by
  have green := slab_green_weighted_row hν hg (le_refl (0:ℝ)) (v:=(0 : Field n M)) (fun _ => le_rfl) i
  unfold absRow
  calc (∑ j,|gibbsN3 n M ν g ε i j| *Real.exp (slabDecayRate ν g*slabDistance i j))
      ≤ ∑ j,3/ν^2*(K⁻¹ i j*Real.exp (slabDecayRate ν g*slabDistance i j)) := by
        refine sum_le_sum fun j _ => ?_
        obtain ⟨_,⟨a,b⟩,_⟩ := small_odd_green hν hg he i j
        have sw : gibbsN3 n M ν g ε i j=positionMoment ν g ε i j 3 1 := position_moment_swap ν g ε i j 3 1
        rw [sw,abs_of_nonneg a,← mul_assoc]
        gcongr
    _ = 3/ν^2*∑ j,K⁻¹ i j*Real.exp (slabDecayRate ν g*slabDistance i j) := by rw [mul_sum]
    _ ≤ _ := by gcongr

/-- The constants: `‖K‖_w`, `‖N_3‖_w`. -/
def stiffW (ν g : ℝ) : ℝ := ν^2+6*g+6*g*Real.exp (slabDecayRate ν g)
def n3W (ν g : ℝ) : ℝ := 3/ν^2*slabGreenBound ν g

include hν hg he in
/-- **`H` is exponentially banded and `H=K+O(ε)`**: for `εC_3 ≤ 1/2`,
`‖H‖_w ≤ 2‖K‖_w` and `‖H-K‖_w ≤ 2εC_3‖K‖_w`. -/
theorem exact_stiffness_banded (hsm : ε*n3W ν g ≤ 1/2) (i : I) :
    absRow (slabDecayRate ν g) (exactStiffness n M ν g ε) i ≤ 2*stiffW ν g ∧
      absRow (slabDecayRate ν g) (exactStiffness n M ν g ε-K) i ≤ 2*ε*n3W ν g*stiffW ν g := by
  set a := slabDecayRate ν g
  have ha : 0 ≤ a := (slab_decay_pos hν hg).le
  set H := exactStiffness n M ν g ε
  have w := exact_stiffness_ward (n:=n) (M:=M) hν hg he
  have hK (k : I) : absRow a K k ≤ stiffW ν g := stiffness_absRow hν hg ha k
  have hN (k : I) : absRow a (gibbsN3 n M ν g ε) k ≤ n3W ν g := gibbsN3_absRow hν hg he k
  have n30 : 0 ≤ n3W ν g := by unfold n3W; have := slab_green_bound_pos hν hg; positivity
  obtain ⟨i0,hi0⟩ := Finite.exists_max (absRow a H)
  set W := absRow a H i0
  have diff (k : I) : absRow a (H-K) k ≤ ε*(n3W ν g*W) := by
    have e : H-K=ε • (gibbsN3 n M ν g ε*H) := by
      conv_lhs => rw [show H=K+ε • (gibbsN3 n M ν g ε*H) from w]
      abel
    have : absRow a (ε • (gibbsN3 n M ν g ε*H)) k=ε*absRow a (gibbsN3 n M ν g ε*H) k := by
      unfold absRow; rw [mul_sum]; refine sum_congr rfl fun j _ => ?_
      rw [Matrix.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg he]; ring
    rw [e,this]
    exact mul_le_mul_of_nonneg_left ((absRow_mul ha _ _ hi0 k).trans
      (mul_le_mul_of_nonneg_right (hN k) (absRow_nonneg _ _ _))) he
  have tri (k : I) : absRow a H k ≤ absRow a K k+absRow a (H-K) k := by
    unfold absRow; rw [← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    have h1 : |H k j| ≤ |K k j|+|(H-K) k j| := by
      have := abs_add_le (K k j) ((H-K) k j)
      rwa [Matrix.sub_apply,add_sub_cancel] at this
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
  have Wb : W ≤ 2*stiffW ν g := by
    have := (tri i0).trans (add_le_add (hK i0) (diff i0))
    have h2 : ε*(n3W ν g*W) ≤ 1/2*W := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hsm (absRow_nonneg _ _ _)
    linarith
  constructor
  · exact (hi0 i).trans Wb
  · refine (diff i).trans ?_
    have : n3W ν g*W ≤ n3W ν g*(2*stiffW ν g) := mul_le_mul_of_nonneg_left Wb n30
    nlinarith

end
end SlabHeat3D
