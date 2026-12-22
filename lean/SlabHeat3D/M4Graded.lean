import SlabHeat3D.M4Concrete
import SlabHeat3D.SlotBijection

/-!
# M4: the graded coordinates of a test

growing.tex, the three-leg weak test: "Fix `x` in degrees `2` through `d_*`
... Write `x_j` for the top coefficient of `Π_jx`."

On `V_{d_*}` the grade `Π_{2i}` (`grV`, `i≥1`) lands in the true Gibbs grade
`gibbsNextGrade (2i-2)` = polynomials of degree `≤2i` orthogonal to degree
`≤2i-2` (`grV_next`). By `physical_unique_grade_array` its element is
`O_{2i}x_{2i}` for a unique symmetric slot array `x_{2i}` (`grade_coords`),
the orthogonal realization `slotObservable` of le:graded.
-/

namespace SlabHeat3D
open MeasureTheory Function SlabHeat3D.FiniteMin
open scoped InnerProductSpace
noncomputable section
set_option backward.isDefEq.respectTransparency false

section chain
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (U : ℕ → Submodule ℝ V)

theorem chainP_mem_succ (hU : Monotone U) (i : ℕ) (x : V) : chainP U i x ∈ U (i+1) := by
  unfold chainP chainQ
  exact (U (i+1)).sub_mem (Submodule.starProjection_apply_mem _ _)
    (hU (Nat.le_succ i) (Submodule.starProjection_apply_mem _ _))

theorem chainP_orth_low (hU : Monotone U) (i : ℕ) (x : V) {y : V} (hy : y ∈ U i) :
    ⟪chainP U i x, y⟫_ℝ=0 := by
  unfold chainP chainQ
  rw [ContinuousLinearMap.sub_apply,inner_sub_left,Submodule.inner_starProjection_left_eq_right,
    Submodule.inner_starProjection_left_eq_right,Submodule.starProjection_eq_self_iff.mpr hy,
    Submodule.starProjection_eq_self_iff.mpr (hU (Nat.le_succ i) hy),sub_self]
end chain

variable {n M : ℕ} [NeZero M] {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε)
local notation "H" => Lp ℝ 2 (gibbs n M ν g ε)
local notation "PS" => gibbsPolynomialSpace (n:=n) (M:=M) hν hg hε
local notation "GR" => grV (n:=n) (M:=M) hν hg hε
local notation "J" => SlabCoord (Site n M)

/-- **`Π_{2i}x` is a true Gibbs grade of degree `2i`.** -/
theorem grV_next (m : ℕ) (i : Fin (m+2)) (hi : 1 ≤ (i:ℕ)) (x : PS (2*(m+1))) :
    ((GR m i x : PS (2*(m+1))) : H) ∈ gibbsNextGrade (n:=n) (M:=M) hν hg hε (2*((i:ℕ)-1)) := by
  have hU := degChain_mono (n:=n) (M:=M) hν hg hε (2*(m+1))
  refine ⟨?_,?_⟩
  · have h := chainP_mem_succ (degChain hν hg hε (2*(m+1))) hU i x
    unfold degChain at h
    simp only [Nat.add_one_ne_zero,if_false,Nat.add_sub_cancel] at h
    rw [show 2*((i:ℕ)-1)+2=2*(i:ℕ) by omega]
    exact h
  · intro z hz
    have hzD : z ∈ PS (2*(m+1)) := polySpace_mono hν hg hε (show (i:ℕ)-1 ≤ m+1 by omega) hz
    have hz' : (⟨z,hzD⟩ : PS (2*(m+1))) ∈ degChain hν hg hε (2*(m+1)) i := by
      unfold degChain
      rw [if_neg (by omega)]
      exact hz
    have h := chainP_orth_low (degChain hν hg hε (2*(m+1))) hU i x hz'
    rw [real_inner_comm]
    exact h

variable (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg hε hs

/-- **The top coefficient `x_{2i}` of `Π_{2i}x`**: `Π_{2i}x=O_{2i}x_{2i}` for a unique
symmetric slot array. -/
theorem grade_coords (m : ℕ) (i : Fin (m+2)) (hi : 1 ≤ (i:ℕ)) (x : PS (2*(m+1))) :
    ∃! a : SlotArray J (2*((i:ℕ)-1)+2), SlotSymmetric a ∧
      (slotObservable hν hg hε U a).val=((GR m i x : PS (2*(m+1))) : H) := by
  obtain ⟨a,⟨ha,e⟩,u⟩ := physical_unique_grade_array hν hg hε hs ⟨_,grV_next hν hg hε m i hi x⟩
  exact ⟨a,⟨ha,congrArg Subtype.val e⟩,fun b ⟨hb,eb⟩ => u b ⟨hb,Subtype.ext eb⟩⟩

end

end SlabHeat3D
