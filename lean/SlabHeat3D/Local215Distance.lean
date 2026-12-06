import SlabHeat3D.Local215Roots
import SlabHeat3D.Local215Exp
import SlabHeat3D.SlabExponentialSum
import SlabHeat3D.Read192Birth
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology NNReal ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "G" => Matrix J J ℝ
local notation "Mat" => Matrix I I ℝ

/-- The phase indices carry the distance of their sites, on both components. -/
def distance215 (i j : J) := slabDistance (site192 i) (site192 j)

omit [NeZero M] in
theorem self215 (i : J) : distance215 i i=0 := slab_distance_self _

omit [NeZero M] in
theorem triangle215 (i j k : J) : distance215 i k≤distance215 i j+distance215 j k :=
  slab_distance_triangle _ _ _

private theorem weighted215 {ι : Type} [Fintype ι] (d : ι → ι → ℝ)
    (sym : ∀ i j,d i j=d j i) {t L D : ℝ} (lp : 0≤L) (dp : 0≤D)
    (cost : ∀ i,(∑ j,Real.exp (-(t/2)*d i j))≤D) {A : Matrix ι ι ℝ}
    (h : ∀ i j,|A i j|≤L*Real.exp (-t*d i j)) : both215 d (t/2) A (L*D) := by
  have row (B : Matrix ι ι ℝ) (e : ∀ i j,|B i j|≤L*Real.exp (-t*d i j)) :
      rows215 d (t/2) B (L*D) := by
    intro i
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (cost i) lp)
    rw [mul_sum]
    apply sum_le_sum; intro j _
    refine (mul_le_mul_of_nonneg_right (e i j) (Real.exp_pos _).le).trans_eq ?_
    rw [mul_assoc,←Real.exp_add]
    congr 2
    ring
  exact ⟨mul_nonneg lp dp,row A h,row Aᵀ (fun i j => by rw [sym]; exact h j i)⟩

theorem site_rows215 {t L : ℝ} (tp : 0<t) (lp : 0≤L) {A : Mat}
    (h : ∀ i j,|A i j|≤L*Real.exp (-t*slabDistance i j)) :
    both215 slabDistance (t/2) A (L*(2*(1+1/(t/2)))^3) :=
  weighted215 _ (fun i j => congrArg Nat.cast (slab_steps_symm i j)) lp (by positivity)
    (fun i => slab_exponential_sum i (half_pos tp)) h

theorem phase_rows215 {t L : ℝ} (tp : 0<t) (lp : 0≤L) {A : G}
    (h : ∀ i j,|A i j|≤L*Real.exp (-t*distance215 i j)) :
    both215 distance215 (t/2) A (L*(2*(2*(1+1/(t/2)))^3)) := by
  refine weighted215 _ (fun i j => congrArg Nat.cast (slab_steps_symm _ _)) lp
    (by positivity) (fun i => ?_) h
  rw [Fintype.sum_sum_type,two_mul]
  exact add_le_add (slab_exponential_sum (site192 i) (half_pos tp))
    (slab_exponential_sum (site192 i) (half_pos tp))

theorem drift_rows215 {t L : ℝ} (tp : 0<t) (lp : 0≤L) {U : Mat}
    (h : ∀ i j,|U i j|≤L*Real.exp (-t*slabDistance i j)) :
    both215 distance215 (t/2) (energyDriftMatrix U)ᵀ
      (max L 2*(2*(2*(1+1/(t/2)))^3)) := by
  apply both215.transpose
  apply phase_rows215 tp (lp.trans (le_max_left _ _))
  have e (i j : I) := (h i j).trans (mul_le_mul_of_nonneg_right (le_max_left L 2)
    (Real.exp_pos _).le)
  rintro (i|i) (j|j)
  · rw [energyDriftMatrix,fromBlocks_apply₁₁,Matrix.zero_apply,abs_zero]
    exact mul_nonneg (lp.trans (le_max_left _ _)) (Real.exp_pos _).le
  · exact e i j
  · rw [energyDriftMatrix,fromBlocks_apply₂₁,Matrix.neg_apply,abs_neg]
    exact e i j
  · rw [energyDriftMatrix,fromBlocks_apply₂₂,Matrix.neg_apply,abs_neg,diagonal_apply]
    split
    · subst j
      rw [self215,mul_zero,Real.exp_zero,mul_one]
      apply le_trans _ (le_max_right _ _)
      unfold friction
      split_ifs <;> norm_num
    · rw [abs_zero]
      exact mul_nonneg (lp.trans (le_max_left _ _)) (Real.exp_pos _).le

end
end SlabHeat3D.EulerSum
