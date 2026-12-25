import SlabHeat3D.M4SelOneOld
import SlabHeat3D.M4GrV

/-!
# M4: the read pair as a product of two-leg readings

growing.tex, proof of le:gr-identities: the selected drift reads the pair `s` of
`𝖣_s=∑_i(a_ia_i^T)_{s_0}(a_ia_i^T)_{s_1}`. Paired with a test `h`,
`|⟨h,𝖣_sK⟩|≤‖D_s(a,a)h‖·‖D_s(a,a)K‖` (`pairD_read_cs`): each term is the inner product of the
two-leg readings at the site `i` (`sm_two_qRead`), and Cauchy–Schwarz over `i`.
-/

namespace SlabHeat3D.Tensor
open Function Finset FiniteMin
open scoped Matrix

variable {J : Type*} [Fintype J] [DecidableEq J] {j : ℕ}
local notation "⟪" x ", " y "⟫" => @inner ℝ _ _ x y

/-- `⟨(Q)_r(Q)_lK,L⟩=⟨(S)_r(S)_lK,(S)_r(S)_lL⟩`. -/
theorem pairD_term2 (c0 : J) (v : J → ℝ) {r l : Fin j} (h : r ≠ l) (K L : Ten J j) :
    ⟪legOp (qm v) r (legOp (qm v) l K), L⟫=
      ⟪legOp (sm c0 v) r (legOp (sm c0 v) l K), legOp (sm c0 v) r (legOp (sm c0 v) l L)⟫ := by
  rw [← sm_tt c0 v,← legOp_mul,← legOp_mul]
  simp only [ContinuousLinearMap.comp_apply]
  rw [inner_legOp,Matrix.transpose_transpose]
  have hc := congrArg (fun T => T (legOp (sm c0 v) l K)) (legOp_comm (sm c0 v) (sm c0 v).transpose h)
  simp only [ContinuousLinearMap.comp_apply] at hc
  rw [hc,inner_legOp,Matrix.transpose_transpose]
  have hc2 := congrArg (fun T => T L) (legOp_comm (sm c0 v) (sm c0 v) h)
  simp only [ContinuousLinearMap.comp_apply] at hc2
  rw [← hc2]

/-- **The two row matrices on the read pair are the two-leg reading at the site `i`.** -/
theorem sm_two_qRead (s : Fin 2 → Fin j) (hs : Injective s) {ι : Type*} (c0 : J) (a : ι → J → ℝ) (i : ι)
    (K : Ten J j) :
    legOp (sm c0 (a i)) (s 0) (legOp (sm c0 (a i)) (s 1) K)=qReadM s hs c0 (fun _ => a) i K := by
  have n01 : s 0 ≠ s 1 := hs.ne (by decide)
  ext t
  rw [qReadM_apply,qReadFun_two]
  simp only [legOp_apply,sm,update_of_ne n01.symm]
  by_cases h0 : t (s 0)=c0
  · by_cases h1 : t (s 1)=c0
    · rw [if_pos ⟨h0,h1⟩]
      simp only [if_pos h0,if_pos h1,mul_sum]
      exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
    · rw [if_neg (fun h => h1 h.2)]
      simp [if_neg h1]
  · rw [if_neg (fun h => h0 h.1)]
    simp [if_neg h0]

/-- **`|⟨𝖣_sK,L⟩|≤‖D_s(a,a)K‖·‖D_s(a,a)L‖`.** -/
theorem pairD_read_cs (s : Fin 2 → Fin j) (hs : Injective s) {ι : Type*} [Fintype ι] (c0 : J) (a : ι → J → ℝ)
    (K L : Ten J j) :
    |⟪pairD a (s 0) (s 1) K, L⟫| ≤ ‖readML s hs (fun _ => a) K‖*‖readML s hs (fun _ => a) L‖ := by
  have n01 : s 0 ≠ s 1 := hs.ne (by decide)
  have e : ⟪pairD a (s 0) (s 1) K, L⟫=∑ i,⟪qReadM s hs c0 (fun _ => a) i K, qReadM s hs c0 (fun _ => a) i L⟫ := by
    simp only [pairD,ContinuousLinearMap.sum_apply,ContinuousLinearMap.comp_apply,sum_inner]
    refine sum_congr rfl fun i _ => ?_
    rw [pairD_term2 c0 (a i) n01,sm_two_qRead s hs c0 a i,sm_two_qRead s hs c0 a i]
  rw [e]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum fun i _ => abs_real_inner_le_norm _ _).trans ?_
  refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans (le_of_eq ?_)
  rw [sum_norm_qReadM,sum_norm_qReadM,Real.sqrt_sq (norm_nonneg _),Real.sqrt_sq (norm_nonneg _)]

end SlabHeat3D.Tensor
