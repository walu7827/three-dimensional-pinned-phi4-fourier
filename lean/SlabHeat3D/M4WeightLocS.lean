import SlabHeat3D.M4WeightLocU
import SlabHeat3D.M4DirSymStep
import SlabHeat3D.M4DirBoundU
import SlabHeat3D.M4Ret2FrzK

/-!
# M4, le:dir-return: the local part of the slab weight

The weight `S(t)` of the slab energy is `sym(1+τ(∑ realMat U E O-C_nH_b+δ_b(B^h)^TB^h))` plus the corrections
`τn^{-1}hcorr` and `n^{-1}sym K_c`, which are built from periodic objects. The first part has exponential
row and column sums in the slab distance, uniformly in the slab (`sloc_cloc`): site matrices with
exponential entry bounds (`sloc_of_entry`), the midpoint kernels `midK` of finite range (`midK_sloc`), blocks
of such (`cloc_blocks`), `realMat` (`realMat_cloc`), the face projection `Γ` and the drift `B`, hence each
`H_l=((B^l)^TΓB^{l+1}+(B^{l+1})^TΓB^l)/2` (`faceHM_cloc`).
-/

namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

/-- Weighted row and column sums for the slab distance on sites. -/
abbrev SLoc (A : Matrix I I ℝ) (μ κ : ℝ) : Prop := RLoc (slabDistance (n:=n) (M:=M)) A μ κ

theorem slabDistance_symm (i j : I) : slabDistance i j=slabDistance j i := by
  unfold slabDistance; rw [slab_steps_symm]

theorem slabDistance_tri (i j k : I) : slabDistance i k ≤ slabDistance i j+slabDistance j k := by
  unfold slabDistance; exact_mod_cast slab_steps_triangle i j k

theorem sloc_mul {A B : Matrix I I ℝ} {μ κ κ' : ℝ} (hμ : 0 ≤ μ) (hA : SLoc A μ κ) (hB : SLoc B μ κ')
    (hκ : 0 ≤ κ) (hκ' : 0 ≤ κ') : SLoc (A*B) μ (κ*κ') :=
  rloc_mul (fun a b c => slabDistance_tri a b c) hμ hA hB hκ hκ'

theorem sloc_transpose {A : Matrix I I ℝ} {μ κ : ℝ} (hA : SLoc A μ κ) : SLoc Aᵀ μ κ :=
  rloc_transpose (fun a b => slabDistance_symm a b) hA

/-- Entry bounds `Qe^{-μ'dist}` give the weighted sums at any rate `μ<μ'`. -/
theorem sloc_of_entry {A : Matrix I I ℝ} {Q μ μ' : ℝ} (hQ : 0 ≤ Q) (hμ : μ<μ')
    (hA : ∀ i k,|A i k| ≤ Q*Real.exp (-(μ'*slabDistance i k))) :
    SLoc A μ (Q*(2*(1+1/(μ'-μ)))^3) := by
  have hs : 0<μ'-μ := by linarith
  refine rloc_of_entry hQ hA (fun i => ?_) (fun k => ?_)
  · simpa only [neg_mul] using slab_exponential_sum i hs
  · refine le_trans (le_of_eq (sum_congr rfl fun i _ => by rw [slabDistance_symm])) ?_
    simpa only [neg_mul] using slab_exponential_sum k hs

/-- **Blocks of site matrices.** -/
theorem cloc_blocks {A B C D : Matrix I I ℝ} {μ κ : ℝ} (hA : SLoc A μ κ) (hB : SLoc B μ κ) (hC : SLoc C μ κ)
    (hD : SLoc D μ κ) : CLoc (fromBlocks A B C D) μ (2*κ) := by
  constructor
  · intro a
    rw [Fintype.sum_sum_type,two_mul]
    cases a with
    | inl i =>
      simp only [fromBlocks_apply₁₁,fromBlocks_apply₁₂,coordDist,coordSite,Sum.elim_inl,Sum.elim_inr,id]
      exact add_le_add (hA.1 i) (hB.1 i)
    | inr i =>
      simp only [fromBlocks_apply₂₁,fromBlocks_apply₂₂,coordDist,coordSite,Sum.elim_inl,Sum.elim_inr,id]
      exact add_le_add (hC.1 i) (hD.1 i)
  · intro b
    rw [Fintype.sum_sum_type,two_mul]
    cases b with
    | inl k =>
      simp only [fromBlocks_apply₁₁,fromBlocks_apply₂₁,coordDist,coordSite,Sum.elim_inl,Sum.elim_inr,id]
      exact add_le_add (hA.2 k) (hC.2 k)
    | inr k =>
      simp only [fromBlocks_apply₁₂,fromBlocks_apply₂₂,coordDist,coordSite,Sum.elim_inl,Sum.elim_inr,id]
      exact add_le_add (hB.2 k) (hD.2 k)

theorem sloc_zero (μ : ℝ) {κ : ℝ} (hκ : 0 ≤ κ) : SLoc (0 : Matrix I I ℝ) μ κ :=
  ⟨fun i => by simpa using hκ,fun j => by simpa using hκ⟩

theorem sloc_one (μ : ℝ) : SLoc (1 : Matrix I I ℝ) μ 1 := rloc_one (fun i => slab_distance_self i) μ

theorem midpoint_mem (l l' : I) : 0 ≤ (((l.1:ℕ):ℝ)+((l'.1:ℕ):ℝ))/(2*n) ∧ (((l.1:ℕ):ℝ)+((l'.1:ℕ):ℝ))/(2*n) ≤ 1 := by
  refine ⟨by positivity,?_⟩
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp
  have h1 : ((l.1:ℕ):ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.mp l.1.isLt
  have h2 : ((l'.1:ℕ):ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.mp l'.1.isLt
  have hn0 : (0:ℝ)<n := by exact_mod_cast h
  have hn : (0:ℝ)<2*n := by linarith
  rw [div_le_one hn]; linarith

/-- **The midpoint kernels are local in the slab distance.** -/
theorem midK_entry {R : ℕ} {A μ Cc : ℝ} (hμ : 0 ≤ μ) (hCc : 0 ≤ Cc) {c : ℝ → ℝ} (hc : ∀ x,0 ≤ x → x ≤ 1 → |c x| ≤ Cc)
    {f : ℤ → Face M → ℝ} (hf : KLoc R A f) (l l' : I) :
    |midK n c f l l'| ≤ Cc*(A*Real.exp (3*μ*R))*Real.exp (-(μ*slabDistance l l')) := by
  simp only [midK,abs_mul]
  obtain ⟨m0,m1⟩ := midpoint_mem l l'
  rw [mul_assoc]
  refine mul_le_mul (hc _ m0 m1) ?_ (abs_nonneg _) hCc
  rw [← neg_mul]
  refine kloc_entry hμ hf fun h => ?_
  obtain ⟨h2,h3⟩ := hf.2.2 _ _ h
  have h1 : |((l.1:ℕ):ℤ)-(l'.1:ℕ)| ≤ R := by
    by_contra hc; push Not at hc; exact h (hf.1 _ _ hc)
  rw [slabDistance_symm]
  unfold slabDistance slabSteps
  simp only [Prod.fst_sub,Prod.snd_sub] at h2 h3
  have : (((l.1.val:ℤ)-l'.1.val).natAbs:ℤ) ≤ R := by rw [Int.natCast_natAbs]; exact h1
  have e1 : ((((l.1.val:ℤ)-l'.1.val).natAbs:ℕ):ℝ) ≤ R := by exact_mod_cast (show ((l.1.val:ℤ)-l'.1.val).natAbs ≤ R by omega)
  have e2 : ((l.2.1-l'.2.1).valMinAbs.natAbs:ℝ) ≤ R := by exact_mod_cast h2
  have e3 : ((l.2.2-l'.2.2).valMinAbs.natAbs:ℝ) ≤ R := by exact_mod_cast h3
  push_cast
  linarith

theorem midK_sloc {R : ℕ} {A μ Cc : ℝ} (hμ : 0<μ) (hCc : 0 ≤ Cc) (hA : 0 ≤ A) {c : ℝ → ℝ}
    (hc : ∀ x,0 ≤ x → x ≤ 1 → |c x| ≤ Cc) {f : ℤ → Face M → ℝ} (hf : KLoc R A f) :
    SLoc (midK n c f) μ (Cc*(A*Real.exp (3*(2*μ)*R))*(2*(1+1/(2*μ-μ)))^3) :=
  sloc_of_entry (by positivity) (by linarith) (midK_entry (by linarith) hCc hc hf)

/-- **`realMat` is local.** -/
theorem realMat_cloc {U E O : Matrix I I ℝ} {μ κU κE κO : ℝ} (hμ : 0 ≤ μ) (hU : SLoc U μ κU) (hE : SLoc E μ κE)
    (hO : SLoc O μ κO) (h0 : 0 ≤ κU) (h1 : 0 ≤ κE) (h2 : 0 ≤ κO) :
    CLoc (realMat U E O) μ (2*(κU*κE*κU+κU*κO+κU*κU*κE)) := by
  have hUE := sloc_mul hμ hU hE h0 h1
  have hUEU := sloc_mul hμ hUE hU (mul_nonneg h0 h1) h0
  have hUO := sloc_mul hμ hU hO h0 h2
  have hOU := sloc_mul hμ hO hU h2 h0
  have hUU := sloc_mul hμ hU hU h0 h0
  have hUUE := sloc_mul hμ hUU hE (mul_nonneg h0 h0) h1
  have hEUU := sloc_mul hμ hE hUU h1 (mul_nonneg h0 h0)
  have hD : SLoc ((1/2:ℝ) • (U*U*E+E*(U*U))) μ (κU*κU*κE) := by
    have := rloc_smul (1/2:ℝ) (rloc_add hUUE hEUU)
    refine rloc_mono this (le_of_eq ?_)
    rw [abs_of_pos (by norm_num : (0:ℝ)<1/2)]; ring
  have hs : 0 ≤ κU*κE*κU+κU*κO+κU*κU*κE := by positivity
  refine cloc_blocks (rloc_mono hUEU ?_) (rloc_mono hUO ?_) (rloc_mono (rloc_neg hOU) ?_) (rloc_mono hD ?_)
  · have : 0 ≤ κU*κO+κU*κU*κE := by positivity
    linarith
  · have : 0 ≤ κU*κE*κU+κU*κU*κE := by positivity
    nlinarith
  · have : 0 ≤ κU*κE*κU+κU*κU*κE := by positivity
    nlinarith
  · have : 0 ≤ κU*κE*κU+κU*κO := by positivity
    linarith

/-- `Γ=diag(0,friction)`. -/
theorem faceGamma_cloc (μ : ℝ) : CLoc (faceGamma (n:=n) (M:=M)) μ 2 := by
  have : (faceGamma (n:=n) (M:=M))=diagonal (Sum.elim (fun _ => 0) (friction (n:=n) (M:=M))) := by
    rw [faceGamma,← fromBlocks_diagonal,diagonal_zero]
  rw [this]
  refine cloc_diagonal (fun a => ?_) μ
  cases a with
  | inl i => simp
  | inr i => simp only [Sum.elim_inr]; rw [abs_of_nonneg (friction_le_two i).1]; exact (friction_le_two i).2

/-- **`H_l` is local.** -/
theorem faceHM_cloc {B : Matrix J J ℝ} {μ κ : ℝ} (hμ : 0 ≤ μ) (hB : CLoc B μ κ) (hκ : 0 ≤ κ) (l : ℕ) :
    CLoc (faceHM B l) μ (2*κ^(2*l+1)) := by
  have hG := faceGamma_cloc (n:=n) (M:=M) μ
  have h1 := cloc_mul hμ (cloc_mul hμ (cloc_transpose (cloc_pow hμ hB hκ l)) hG (pow_nonneg hκ l) (by norm_num))
    (cloc_pow hμ hB hκ (l+1)) (by positivity) (pow_nonneg hκ (l+1))
  have h2 := cloc_mul hμ (cloc_mul hμ (cloc_transpose (cloc_pow hμ hB hκ (l+1))) hG (pow_nonneg hκ (l+1)) (by norm_num))
    (cloc_pow hμ hB hκ l) (by positivity) (pow_nonneg hκ l)
  have := rloc_smul (1/2:ℝ) (rloc_add h1 h2)
  refine rloc_mono this (le_of_eq ?_)
  rw [abs_of_pos (by norm_num : (0:ℝ)<1/2)]; ring

/-- **Sums of `H_l` with bounded coefficients.** -/
theorem faceH_cloc {B : Matrix J J ℝ} {μ κ K : ℝ} (hμ : 0 ≤ μ) (hB : CLoc B μ κ) (hκ : 0 ≤ κ) (q : ℕ)
    (c : ℕ → ℝ) (hc : ∀ l,|c l| ≤ K) :
    CLoc (∑ l ∈ range q,c l • faceHM B l) μ (∑ l ∈ range q,K*(2*κ^(2*l+1))) := by
  refine rloc_sum _ fun l _ => rloc_mono (rloc_smul (c l) (faceHM_cloc hμ hB hκ l)) ?_
  exact mul_le_mul_of_nonneg_right (hc l) (by positivity)

/-- `sym A=(A+A^T)/2`. -/
theorem cloc_sym {A : Matrix J J ℝ} {μ κ : ℝ} (hA : CLoc A μ κ) : CLoc ((1/2:ℝ) • (A+Aᵀ)) μ κ := by
  have := rloc_smul (1/2:ℝ) (rloc_add hA (cloc_transpose hA))
  refine rloc_mono this (le_of_eq ?_)
  rw [abs_of_pos (by norm_num : (0:ℝ)<1/2)]; ring

end
end SlabHeat3D
