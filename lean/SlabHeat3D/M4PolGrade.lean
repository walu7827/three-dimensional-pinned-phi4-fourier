import SlabHeat3D.M4Graded

/-!
# M4: a true Gibbs grade is fixed by its own grade projection

technical.tex: `Z_pol=∑_iO_{j_i}Z_i∈W`. Each `O_jZ` is a true Gibbs grade of degree `j`
(`gibbsNextGrade (j-2)`); in `V_{d_*}` the grade projections `Π_{2i}` (`grV`) fix it at its own
degree and kill it at every other (`grV_of_grade`).
-/

namespace SlabHeat3D
open FiniteMin
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M] {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε)
local notation "H" => MeasureTheory.Lp ℝ 2 (gibbs n M ν g ε)
local notation "PS" => gibbsPolynomialSpace (n:=n) (M:=M) hν hg hε
local notation "GR" => grV (n:=n) (M:=M) hν hg hε

/-- `Q_k w` for a grade `w` of degree `2l`: `w` if `k≥l+1`, `0` if `k≤l`. -/
theorem chainQ_of_grade (m : ℕ) {l : ℕ} (w : PS (2*(m+1)))
    (hw : (w : H) ∈ gibbsNextGrade (n:=n) (M:=M) hν hg hε (2*(l-1))) (hl : 1 ≤ l) (k : ℕ) :
    chainQ (degChain hν hg hε (2*(m+1))) k w=if l+1 ≤ k then w else 0 := by
  change (degChain hν hg hε (2*(m+1)) k).starProjection w=_
  split_ifs with hk
  · rw [Submodule.starProjection_eq_self_iff]
    unfold degChain
    rw [if_neg (by omega)]
    change (w : H) ∈ PS (2*(k-1))
    exact (polySpace_mono hν hg hε (show l ≤ k-1 by omega)) (by
      have := hw.1; rwa [show 2*(l-1)+2=2*l by omega] at this)
  · rw [Submodule.starProjection_apply_eq_zero_iff]
    intro z hz
    unfold degChain at hz
    split_ifs at hz with h0
    · rw [(Submodule.mem_bot ℝ).mp hz,inner_zero_left]
    · have hz' : (z : H) ∈ PS (2*(l-1)) := polySpace_mono hν hg hε (show k-1 ≤ l-1 by omega) hz
      have := hw.2 _ hz'
      exact this

/-- **`Π_{2i}w=𝟏_{i=l}w`** for a true Gibbs grade `w` of degree `2l`. -/
theorem grV_of_grade (m : ℕ) {l : ℕ} (w : PS (2*(m+1)))
    (hw : (w : H) ∈ gibbsNextGrade (n:=n) (M:=M) hν hg hε (2*(l-1))) (hl : 1 ≤ l) (i : Fin (m+2)) :
    GR m i w=if (i:ℕ)=l then w else 0 := by
  have e : GR m i w=chainQ (degChain hν hg hε (2*(m+1))) ((i:ℕ)+1) w-chainQ (degChain hν hg hε (2*(m+1))) (i:ℕ) w := rfl
  rw [e,chainQ_of_grade hν hg hε m w hw hl,chainQ_of_grade hν hg hε m w hw hl]
  by_cases h : (i:ℕ)=l
  · rw [if_pos (by omega),if_neg (by omega),if_pos h,sub_zero]
  · rw [if_neg h]
    by_cases h2 : l+1 ≤ (i:ℕ)
    · rw [if_pos (by omega),if_pos h2,sub_self]
    · rw [if_neg (by omega),if_neg h2,sub_zero]

end
end SlabHeat3D
