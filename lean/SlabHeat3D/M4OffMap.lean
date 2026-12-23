import SlabHeat3D.M4ReadOneSlab
import SlabHeat3D.M4OffNorm

/-!
# M4: the relative offsets on the slab

growing.tex, proof of le:gr-identities: "Fixing the base point, ... relative offsets of size
`O(n^{2/10000})` are enumerated." A pair of sites `(i,l)` has one offset `δ=(l_1-i_1,l_⊥-i_⊥)`:
`offMap δ i=some l` exactly for it (`offMap_cover`), each `offMap δ` is injective where defined
(`offMap_inj`), and the distance of the pair is the length of the offset (`offMap_dist`).
With the offsets of M4OffNorm (`Off`, `offLen`, `offLen_sum`) a cut at `|δ|≤R` gives
`∑_δmin(a,be^{-μ|δ|})≤ae(2(1+R))³+be^{-μR/2}(2(1+2/μ))³` (`offset_cut`).
-/

namespace SlabHeat3D
open Finset
noncomputable section

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M

/-- The site at offset `δ` from `i`, if it is in the slab. -/
def offMap (δ : Off n M) (i : I) : Option I :=
  if h : n ≤ i.1.val+δ.1.val ∧ i.1.val+δ.1.val ≤ 2*n then
    some (⟨i.1.val+δ.1.val-n,by omega⟩,i.2+δ.2) else none

theorem offMap_inj (δ : Off n M) : OptInj (offMap δ) := by
  intro i i' y h1 h2
  unfold offMap at h1 h2
  split_ifs at h1 h2 with ha hb
  simp only [Option.some.injEq] at h1 h2
  rw [← h2] at h1
  simp only [Prod.mk.injEq,Fin.mk.injEq,add_left_inj] at h1
  exact Prod.ext (Fin.ext (by omega)) h1.2

omit [NeZero M] in
theorem offMap_cover (i l : I) : ∃! δ : Off n M,offMap δ i=some l := by
  have hl := l.1.isLt; have hi := i.1.isLt
  refine ⟨(⟨l.1.val+n-i.1.val,by omega⟩,l.2-i.2),?_,?_⟩
  · show offMap _ i=some l
    unfold offMap
    rw [dif_pos (by simp only; omega)]
    simp only [Option.some.injEq]
    refine Prod.ext (Fin.ext (by simp only; omega)) ?_
    simp
  · rintro ⟨a,z⟩ h
    have h' : offMap (a,z) i=some l := h
    unfold offMap at h'
    split_ifs at h' with ha
    obtain ⟨h1,h2⟩ := Prod.ext_iff.mp (Option.some.inj h')
    have h1v : i.1.val+a.val-n=l.1.val := congrArg Fin.val h1
    have ha' : n ≤ i.1.val+a.val := ha.1
    refine Prod.ext (Fin.ext ?_) ?_
    · show a.val=l.1.val+n-i.1.val
      omega
    · show z=l.2-i.2
      have h2' : i.2+z=l.2 := h2
      rw [← h2']; abel

omit [NeZero M] in
theorem offMap_dist {δ : Off n M} {i l : I} (h : offMap δ i=some l) : slabDistance i l=(offLen δ:ℝ) := by
  unfold offMap at h
  split_ifs at h with ha
  simp only [Option.some.injEq] at h
  subst h
  unfold slabDistance slabSteps offLen
  simp only [Prod.fst_add,Prod.snd_add,add_sub_cancel_left]
  congr 3
  dsimp only; omega

/-- **The cut at offset length `R`.** -/
theorem offset_cut {μ R a b : ℝ} (hμ : 0<μ) (hR : 0<R) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∑ δ : Off n M,min a (b*Real.exp (-μ*offLen δ)) ≤
      a*(Real.exp 1*(2*(1+R))^3)+b*Real.exp (-(μ*R/2))*(2*(1+2/μ))^3 := by
  have hpt : ∀ δ : Off n M,min a (b*Real.exp (-μ*offLen δ)) ≤
      a*(Real.exp 1*Real.exp (-(1/R)*offLen δ))+b*Real.exp (-(μ*R/2))*Real.exp (-(μ/2)*offLen δ) := by
    intro δ
    have hl : (0:ℝ) ≤ offLen δ := Nat.cast_nonneg _
    by_cases h : offLen δ ≤ R
    · have : 1 ≤ Real.exp 1*Real.exp (-(1/R)*offLen δ) := by
        rw [← Real.exp_add]; apply Real.one_le_exp
        have : offLen δ/R ≤ 1 := (div_le_one hR).mpr h
        have e : -(1/R)*offLen δ=-(offLen δ/R) := by ring
        linarith
      have h1 : min a (b*Real.exp (-μ*offLen δ)) ≤ a*(Real.exp 1*Real.exp (-(1/R)*offLen δ)) :=
        (min_le_left _ _).trans (le_mul_of_one_le_right ha this)
      have h2 : 0 ≤ b*Real.exp (-(μ*R/2))*Real.exp (-(μ/2)*offLen δ) := by positivity
      linarith
    · push Not at h
      have h1 : min a (b*Real.exp (-μ*offLen δ)) ≤ b*Real.exp (-(μ*R/2))*Real.exp (-(μ/2)*offLen δ) := by
        refine (min_le_right _ _).trans ?_
        rw [mul_assoc,← Real.exp_add]
        gcongr
        nlinarith
      have h2 : 0 ≤ a*(Real.exp 1*Real.exp (-(1/R)*offLen δ)) := by positivity
      linarith
  refine (sum_le_sum fun δ _ => hpt δ).trans ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum,← mul_sum]
  have h1 := offLen_sum (n:=n) (M:=M) (show 0<1/R by positivity)
  have h2 := offLen_sum (n:=n) (M:=M) (show 0<μ/2 by positivity)
  rw [one_div_one_div] at h1
  rw [show 1/(μ/2)=2/μ by field_simp] at h2
  gcongr

end

end SlabHeat3D
