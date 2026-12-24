import SlabHeat3D.M4DirTail

/-!
# M4: comparing the weight on the other legs with multiples of the identity

directional.tex, le:dir-transport: "replacing `S_{≠i}` by `∏S_h^{1/2}` on both sides costs only the
factor `2^j` in the band", with `I/2≤S≤3I/2` (eq:dir-S). For a positive one-leg form `P`:
`2^{1-j}⟨P_r⟩_Z≤⟨S_{≠r}P_r⟩_Z≤(3/2)^{j-1}⟨P_r⟩_Z`. Tensor products of positive matrices are positive
and monotone in each factor (`prodOp_psd`, `prodOp_mono`).
-/

namespace SlabHeat3D
open Finset Matrix Function Tensor

variable {J : Type*} [Fintype J] [DecidableEq J] {j : ℕ}

theorem prodOp_psd {A : Fin j → Matrix J J ℝ} (hA : ∀ h,(A h).PosSemidef) (Z : Ten J j) :
    0 ≤ inner ℝ (prodOp A Z) Z := by
  choose T hT using fun h => psd_factor (hA h)
  have e : A=fun h => (T h)ᵀ*T h := funext hT
  rw [e,← prodOp_comp (fun h => (T h)ᵀ) T,ContinuousLinearMap.comp_apply,inner_prodOp]
  simp only [transpose_transpose]
  exact real_inner_self_nonneg

theorem prodOp_update_add (A : Fin j → Matrix J J ℝ) (r : Fin j) (X Y : Matrix J J ℝ) :
    prodOp (update A r (X+Y))=prodOp (update A r X)+prodOp (update A r Y) := by
  rw [prodOp_update_eq,prodOp_update_eq A r X,prodOp_update_eq A r Y,legOp_add,
    ContinuousLinearMap.comp_add]

theorem psd_sub_add {A B : Matrix J J ℝ} (hA : A.PosSemidef) (hd : (B-A).PosSemidef) : B.PosSemidef := by
  have := hA.add hd; rwa [add_sub_cancel] at this

/-- **Tensor products are monotone** in the Loewner order of the factors. -/
theorem prodOp_mono {A A' : Fin j → Matrix J J ℝ} (hA : ∀ h,(A h).PosSemidef) (hd : ∀ h,(A' h-A h).PosSemidef)
    (Z : Ten J j) : inner ℝ (prodOp A Z) Z ≤ inner ℝ (prodOp A' Z) Z := by
  classical
  let Bf : Finset (Fin j) → Fin j → Matrix J J ℝ := fun F h => if h ∈ F then A' h else A h
  have hB : ∀ F h,(Bf F h).PosSemidef := fun F h => by
    simp only [Bf]; split_ifs
    · exact psd_sub_add (hA h) (hd h)
    · exact hA h
  have key : ∀ F,inner ℝ (prodOp A Z) Z ≤ inner ℝ (prodOp (Bf F) Z) Z := by
    intro F
    induction F using Finset.induction_on with
    | empty => have : Bf ∅=A := funext fun h => by simp [Bf]
               rw [this]
    | insert a F ha ih =>
      have e1 : Bf (insert a F)=update (Bf F) a (A a+(A' a-A a)) := by
        funext h
        by_cases hh : h=a
        · subst hh; simp [Bf]
        · rw [update_of_ne hh]; simp [Bf,hh]
      have e2 : Bf F=update (Bf F) a (A a) := by
        funext h
        by_cases hh : h=a
        · subst hh; simp [Bf,ha]
        · rw [update_of_ne hh]
      rw [e1,prodOp_update_add,ContinuousLinearMap.add_apply,inner_add_left,← e2]
      have : 0 ≤ inner ℝ (prodOp (update (Bf F) a (A' a-A a)) Z) Z := by
        refine prodOp_psd (fun h => ?_) Z
        by_cases hh : h=a
        · subst hh; rw [update_self]; exact hd h
        · rw [update_of_ne hh]; exact hB F h
      linarith
  have : Bf univ=A' := funext fun h => by simp [Bf]
  have k := key univ
  rwa [this] at k

theorem prodOp_smul (c : Fin j → ℝ) (A : Fin j → Matrix J J ℝ) :
    prodOp (fun h => c h • A h)=(∏ h,c h) • prodOp A := by
  ext K a
  simp only [prodOp_apply,smul_apply,smul_eq_mul,ContinuousLinearMap.smul_apply,PiLp.smul_apply,prod_mul_distrib,
    mul_sum]
  exact sum_congr rfl fun b _ => by ring

theorem prod_update_const (r : Fin j) (c : ℝ) : ∏ h,update (fun _ => c) r (1:ℝ) h=c^(j-1) := by
  rw [Finset.prod_update_of_mem (mem_univ r),one_mul,prod_const,card_sdiff,card_univ,Fintype.card_fin]
  all_goals simp

theorem prodOp_scalar (r : Fin j) (c : ℝ) (P : Matrix J J ℝ) (Z : Ten J j) :
    inner ℝ (prodOp (update (fun _ => c • (1 : Matrix J J ℝ)) r P) Z) Z=c^(j-1)*inner ℝ (legOp P r Z) Z := by
  have e : update (fun _ => c • (1 : Matrix J J ℝ)) r P=fun h => update (fun _ => c) r (1:ℝ) h •
      update (fun _ => (1 : Matrix J J ℝ)) r P h := by
    funext h
    by_cases hh : h=r
    · subst hh; simp
    · simp [update_of_ne hh]
  rw [e,prodOp_smul,prod_update_const,← legOp_eq_prodOp,ContinuousLinearMap.smul_apply,real_inner_smul_left]

/-- **The weight on the other legs against multiples of the identity**: if `c'I≤S≤cI` and `P≥0`,
`c'^{j-1}⟨P_r⟩_Z≤⟨S_{≠r}P_r⟩_Z≤c^{j-1}⟨P_r⟩_Z`. -/
theorem weight_compare {S P : Matrix J J ℝ} {c c' : ℝ} (hc' : 0 ≤ c') (hS : S.PosSemidef)
    (hup : (c • (1 : Matrix J J ℝ)-S).PosSemidef) (hlo : (S-c' • (1 : Matrix J J ℝ)).PosSemidef)
    (hP : P.PosSemidef) (r : Fin j) (Z : Ten J j) :
    c'^(j-1)*inner ℝ (legOp P r Z) Z ≤ inner ℝ (prodOp (update (fun _ => S) r 1) (legOp P r Z)) Z ∧
    inner ℝ (prodOp (update (fun _ => S) r 1) (legOp P r Z)) Z ≤ c^(j-1)*inner ℝ (legOp P r Z) Z := by
  have e : prodOp (update (fun _ => S) r 1) (legOp P r Z)=prodOp (update (fun _ => S) r P) Z := by
    rw [prodOp_update_eq (fun _ => S) r P]; rfl
  rw [e,← prodOp_scalar,← prodOp_scalar]
  have hz : (P-P).PosSemidef := by rw [sub_self]; exact PosSemidef.zero
  have h1 : (c' • (1 : Matrix J J ℝ)).PosSemidef := PosSemidef.one.smul hc'
  constructor
  · refine prodOp_mono (fun h => ?_) (fun h => ?_) Z
    · by_cases hh : h=r
      · subst hh; rw [update_self]; exact hP
      · rw [update_of_ne hh]; exact h1
    · by_cases hh : h=r
      · subst hh; simp only [update_self]; exact hz
      · simp only [update_of_ne hh]; exact hlo
  · refine prodOp_mono (fun h => ?_) (fun h => ?_) Z
    · by_cases hh : h=r
      · subst hh; rw [update_self]; exact hP
      · rw [update_of_ne hh]; exact hS
    · by_cases hh : h=r
      · subst hh; simp only [update_self]; exact hz
      · simp only [update_of_ne hh]; exact hup

end SlabHeat3D
