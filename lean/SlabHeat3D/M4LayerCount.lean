import SlabHeat3D.M4ProdBasis

/-!
# M4: the counting argument of le:gr-layer (third bound), abstract form

growing.tex, le:gr-layer, proof of the third bound: "Fix all spectral indices of
the other legs and the transverse wave number and sign of leg `i`. The remaining
normal angles then lie in an interval of length `Cn^{-1/8}`, so there are at
most `C(1+n^{1-1/16})` of them, and each normalized cosine is at most
`√(2/(n+1))` on the given layer. Cauchy–Schwarz over these normal indices and
orthogonality in the unrestricted ones give the third bound."

`one_leg_count`: one-leg vectors `e_β` with classes `κ(β)` (transverse wave number
and sign) that stay orthogonal after restriction to the layer `L`, each of layer
mass `≤b`, and at most `N` indices per class with eigenvalue in `[μ-δ,μ+δ]`. Then a
combination supported there has layer mass `≤Nb` times its coefficient mass.
-/

namespace SlabHeat3D.ProdBasis
open Finset Function
open scoped ComplexConjugate
noncomputable section

variable {J B K : Type*} [Fintype J] [DecidableEq J] [Fintype B] [DecidableEq B] [DecidableEq K]

theorem normSq_sum_eq (L : Finset J) (e : B → J → ℂ) (d : B → ℂ) :
    ((∑ x ∈ L,Complex.normSq (∑ β,d β*e β x) : ℝ) : ℂ)=
      ∑ β,∑ β',conj (d β)*d β'*∑ x ∈ L,conj (e β x)*e β' x := by
  push_cast
  have h : ∀ x,(Complex.normSq (∑ β,d β*e β x):ℂ)=∑ β,∑ β',conj (d β)*d β'*(conj (e β x)*e β' x) := by
    intro x
    rw [Complex.normSq_eq_conj_mul_self,map_sum,sum_mul]
    refine sum_congr rfl fun β _ => ?_
    rw [mul_sum]; refine sum_congr rfl fun β' _ => ?_
    simp only [map_mul]; ring
  simp only [h]
  rw [sum_comm]
  refine sum_congr rfl fun β _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun β' _ => by rw [mul_sum]

theorem layer_gram_le (L : Finset J) (e : B → J → ℂ) {b : ℝ} (hb : ∀ β,∑ x ∈ L,‖e β x‖^2 ≤ b) (β β' : B) :
    ‖∑ x ∈ L,conj (e β x)*e β' x‖ ≤ b := by
  refine (norm_sum_le _ _).trans ?_
  have : ∀ x ∈ L,‖conj (e β x)*e β' x‖ ≤ (‖e β x‖^2+‖e β' x‖^2)/2 := by
    intro x _
    rw [norm_mul,Complex.norm_conj]
    nlinarith [sq_nonneg (‖e β x‖-‖e β' x‖)]
  refine (sum_le_sum this).trans ?_
  rw [← sum_div,sum_add_distrib]
  linarith [hb β,hb β']

/-- **The one-leg counting bound.** -/
theorem one_leg_count (L : Finset J) (e : B → J → ℂ) (κ : B → K)
    (hL : ∀ β β',κ β ≠ κ β' → ∑ x ∈ L,conj (e β x)*e β' x=0)
    {b : ℝ} (hb : ∀ β,∑ x ∈ L,‖e β x‖^2 ≤ b) (lam : B → ℝ) {δ : ℝ} {N : ℕ}
    (hN : ∀ (k : K) (μ : ℝ),(univ.filter fun β => κ β=k ∧ |lam β-μ| ≤ δ).card ≤ N)
    (μ : ℝ) (d : B → ℂ) (hd : ∀ β,d β ≠ 0 → |lam β-μ| ≤ δ) :
    ∑ x ∈ L,Complex.normSq (∑ β,d β*e β x) ≤ N*b*∑ β,‖d β‖^2 := by
  rcases isEmpty_or_nonempty B with hB|hB
  · simp
  have hb0 : 0 ≤ b := (sum_nonneg fun _ _ => sq_nonneg _).trans (hb (Classical.arbitrary B))
  set G : B → B → ℂ := fun β β' => ∑ x ∈ L,conj (e β x)*e β' x
  set w : B → B → ℝ := fun β β' => if κ β=κ β' then b else 0
  have hG : ∀ β β',‖G β β'‖ ≤ w β β' := by
    intro β β'
    by_cases h : κ β=κ β'
    · simp only [w,if_pos h]; exact layer_gram_le L e hb β β'
    · simp only [w,if_neg h,G]; rw [hL β β' h]; simp
  have key : ∑ x ∈ L,Complex.normSq (∑ β,d β*e β x) ≤ ∑ β,∑ β',‖d β‖*‖d β'‖*w β β' := by
    have h0 : 0 ≤ ∑ x ∈ L,Complex.normSq (∑ β,d β*e β x) := sum_nonneg fun _ _ => Complex.normSq_nonneg _
    have h1 := normSq_sum_eq L e d
    calc ∑ x ∈ L,Complex.normSq (∑ β,d β*e β x)
        = ‖((∑ x ∈ L,Complex.normSq (∑ β,d β*e β x) : ℝ) : ℂ)‖ := by
          rw [Complex.norm_real,Real.norm_of_nonneg h0]
      _ = ‖∑ β,∑ β',conj (d β)*d β'*G β β'‖ := by rw [h1]
      _ ≤ ∑ β,∑ β',‖conj (d β)*d β'*G β β'‖ :=
          (norm_sum_le _ _).trans (sum_le_sum fun β _ => norm_sum_le _ _)
      _ ≤ ∑ β,∑ β',‖d β‖*‖d β'‖*w β β' := by
          refine sum_le_sum fun β _ => sum_le_sum fun β' _ => ?_
          rw [norm_mul,norm_mul,Complex.norm_conj]
          exact mul_le_mul_of_nonneg_left (hG β β') (by positivity)
  set ind : B → ℝ := fun β => if d β ≠ 0 then 1 else 0
  have amgm : ∀ β β',‖d β‖*‖d β'‖ ≤ (‖d β‖^2*ind β'+‖d β'‖^2*ind β)/2 := by
    intro β β'
    by_cases h1 : d β=0
    · simp [h1,ind]
    by_cases h2 : d β'=0
    · simp [h2,ind]
    simp only [ind,if_pos h1,if_pos h2,mul_one]
    nlinarith [sq_nonneg (‖d β‖-‖d β'‖)]
  have hw0 : ∀ β β',0 ≤ w β β' := fun β β' => by simp only [w]; split_ifs <;> simp [hb0]
  have cnt : ∀ β,∑ β',ind β'*w β β' ≤ N*b := by
    intro β
    calc ∑ β',ind β'*w β β'=b*((univ.filter fun β' => d β' ≠ 0 ∧ κ β=κ β').card:ℝ) := by
          rw [card_eq_sum_ones,Nat.cast_sum,mul_sum,sum_filter]
          refine sum_congr rfl fun β' _ => ?_
          simp only [ind,w]
          by_cases h1 : d β'=0 <;> by_cases h2 : κ β=κ β' <;> simp [h1,h2]
      _ ≤ b*N := by
          refine mul_le_mul_of_nonneg_left ?_ hb0
          have hsub : (univ.filter fun β' => d β' ≠ 0 ∧ κ β=κ β') ⊆
              (univ.filter fun β' => κ β'=κ β ∧ |lam β'-μ| ≤ δ) := by
            intro β' hβ'
            simp only [mem_filter,mem_univ,true_and] at hβ' ⊢
            exact ⟨hβ'.2.symm,hd β' hβ'.1⟩
          exact_mod_cast (card_le_card hsub).trans (hN (κ β) μ)
      _ = N*b := by ring
  have cnt' : ∀ β',∑ β,ind β*w β β' ≤ N*b := by
    intro β'
    have : ∀ β,w β β'=w β' β := fun β => by
      simp only [w]; by_cases h : κ β=κ β'
      · rw [if_pos h,if_pos h.symm]
      · rw [if_neg h,if_neg (Ne.symm h)]
    simp only [this]; exact cnt β'
  refine key.trans ?_
  calc ∑ β,∑ β',‖d β‖*‖d β'‖*w β β'
      ≤ ∑ β,∑ β',(‖d β‖^2*ind β'+‖d β'‖^2*ind β)/2*w β β' :=
        sum_le_sum fun β _ => sum_le_sum fun β' _ => mul_le_mul_of_nonneg_right (amgm β β') (hw0 β β')
    _ = (∑ β,‖d β‖^2*∑ β',ind β'*w β β'+∑ β',‖d β'‖^2*∑ β,ind β*w β β')/2 := by
        rw [show ∑ β',‖d β'‖^2*∑ β,ind β*w β β'=∑ β,∑ β',‖d β'‖^2*(ind β*w β β') by
          rw [sum_comm]; exact sum_congr rfl fun β' _ => by rw [mul_sum]]
        rw [← sum_add_distrib,sum_div]
        refine sum_congr rfl fun β _ => ?_
        rw [mul_sum,← sum_add_distrib,sum_div]
        exact sum_congr rfl fun β' _ => by ring
    _ ≤ (∑ β,‖d β‖^2*(N*b)+∑ β',‖d β'‖^2*(N*b))/2 := by
        gcongr with β _ β' _
        · exact cnt β
        · exact cnt' β'
    _ = N*b*∑ β,‖d β‖^2 := by rw [← sum_mul]; ring

/-! ### Splitting off one leg -/

section split
variable {j : ℕ} (i : Fin j) {X : Type*}

/-- `sp(x,ρ)`: the label with `x` on leg `i` and `ρ` on the others. -/
def sp (x : X) (ρ : {m // m ≠ i} → X) : Fin j → X := (Equiv.piSplitAt i (fun _ => X)).symm (x,ρ)

theorem sp_self (x : X) (ρ : {m // m ≠ i} → X) : sp i x ρ i=x := by simp [sp,Equiv.piSplitAt]

theorem sp_ne (x : X) (ρ : {m // m ≠ i} → X) (m : {m // m ≠ i}) : sp i x ρ m=ρ m := by
  simp [sp,Equiv.piSplitAt,m.2]

theorem sum_sp [Fintype X] [DecidableEq X] {R : Type*} [AddCommMonoid R] (f : (Fin j → X) → R) :
    ∑ t,f t=∑ x,∑ ρ : {m // m ≠ i} → X,f (sp i x ρ) := by
  rw [← (Equiv.piSplitAt i (fun _ => X)).symm.sum_comp,Fintype.sum_prod_type]; rfl

theorem prodVec_sp (e : B → J → ℂ) (β : B) (γ : {m // m ≠ i} → B) (x : J) (ρ : {m // m ≠ i} → J) :
    prodVec e (sp i β γ) (sp i x ρ)=e β x*prodVec e γ ρ := by
  rw [prodVec,Fintype.prod_eq_mul_prod_subtype_ne _ i,sp_self,sp_self]
  congr 1
  exact Finset.prod_congr rfl fun m _ => by rw [sp_ne,sp_ne]

theorem sum_lam_sp (lam : B → ℝ) (β : B) (γ : {m // m ≠ i} → B) :
    ∑ m,lam (sp i β γ m)=lam β+∑ m,lam (γ m) := by
  rw [Fintype.sum_eq_add_sum_subtype_ne _ i,sp_self]
  congr 1
  exact Finset.sum_congr rfl fun m _ => by rw [sp_ne]

end split

/-- **The tensor counting bound**: with `Ω(α)=∑_mλ(α_m)`, for any coefficient array `c`,
the layer mass on leg `i` of `Z=∑_αc_αE_α` is at most `2Nb‖c‖²+2δ^{-2}‖Ωc‖²`. -/
theorem tensor_layer_count {e : B → J → ℂ} (ho : Orth e) (L : Finset J) (κ : B → K)
    (hL : ∀ β β',κ β ≠ κ β' → ∑ x ∈ L,conj (e β x)*e β' x=0)
    {b : ℝ} (hb : ∀ β,∑ x ∈ L,‖e β x‖^2 ≤ b) (lam : B → ℝ) {δ : ℝ} (hδ : 0<δ) {N : ℕ}
    (hN : ∀ (k : K) (μ : ℝ),(univ.filter fun β => κ β=k ∧ |lam β-μ| ≤ δ).card ≤ N)
    {j : ℕ} (i : Fin j) (c : (Fin j → B) → ℂ) :
    ∑ t ∈ univ.filter (fun t : Fin j → J => t i ∈ L),Complex.normSq (∑ α,c α*prodVec e α t) ≤
      2*N*b*∑ α,‖c α‖^2+2/δ^2*∑ α,‖((∑ m,lam (α m):ℝ):ℂ)*c α‖^2 := by
  set Ω : (Fin j → B) → ℝ := fun α => ∑ m,lam (α m)
  set cs : (Fin j → B) → ℂ := fun α => if |Ω α| ≤ δ then c α else 0
  set cb : (Fin j → B) → ℂ := fun α => c α-cs α
  have hsplit : ∀ t,∑ α,c α*prodVec e α t=∑ α,cs α*prodVec e α t+∑ α,cb α*prodVec e α t := by
    intro t; rw [← sum_add_distrib]; exact sum_congr rfl fun α _ => by simp only [cb]; ring
  have hpo := prod_orth (ι:=Fin j) ho
  -- the big part
  have hbig : ∑ t ∈ univ.filter (fun t : Fin j → J => t i ∈ L),Complex.normSq (∑ α,cb α*prodVec e α t) ≤
      1/δ^2*∑ α,‖((Ω α:ℝ):ℂ)*c α‖^2 := by
    refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Complex.normSq_nonneg _).trans ?_
    rw [pyth hpo cb,mul_sum]
    refine sum_le_sum fun α _ => ?_
    simp only [cb,cs]
    split_ifs with h
    · simp; positivity
    · rw [sub_zero,← Complex.sq_norm,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
      push_neg at h
      have h2 : δ^2 ≤ Ω α^2 := by nlinarith [abs_nonneg (Ω α),sq_abs (Ω α)]
      rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg ‖c α‖]
  -- the small part, leg by leg
  have hsmall : ∑ t ∈ univ.filter (fun t : Fin j → J => t i ∈ L),Complex.normSq (∑ α,cs α*prodVec e α t) ≤
      N*b*∑ α,‖c α‖^2 := by
    rw [sum_filter,sum_sp i]
    have hpo' := prod_orth (ι:={m // m ≠ i}) ho
    set F : J → ({m // m ≠ i} → B) → ℂ := fun x γ => ∑ β,cs (sp i β γ)*e β x
    have hZ : ∀ x ρ,∑ α,cs α*prodVec e α (sp i x ρ)=∑ γ,F x γ*prodVec e γ ρ := by
      intro x ρ
      rw [sum_sp i]
      simp only [prodVec_sp,F,sum_mul]
      rw [sum_comm]
      exact sum_congr rfl fun β _ => sum_congr rfl fun γ _ => by ring
    have e1 : ∀ x,(∑ ρ : {m // m ≠ i} → J,if sp i x ρ i ∈ L then
        Complex.normSq (∑ α,cs α*prodVec e α (sp i x ρ)) else 0)=
        if x ∈ L then ∑ γ,Complex.normSq (F x γ) else 0 := by
      intro x
      simp only [sp_self]
      split_ifs
      · simp only [hZ]; exact pyth hpo' (F x)
      · simp
    simp only [e1]
    rw [← sum_filter,sum_comm]
    calc ∑ γ,∑ x ∈ univ.filter (· ∈ L),Complex.normSq (F x γ)
        ≤ ∑ γ : {m // m ≠ i} → B,N*b*∑ β,‖cs (sp i β γ)‖^2 := by
          refine sum_le_sum fun γ _ => ?_
          rw [filter_mem_eq_inter,univ_inter]
          refine one_leg_count L e κ hL hb lam hN (-(∑ m,lam (γ m))) (fun β => cs (sp i β γ)) ?_
          intro β hβ
          simp only [cs] at hβ
          split_ifs at hβ with h
          · simp only [Ω,sum_lam_sp] at h
            rwa [sub_neg_eq_add]
          · exact absurd rfl hβ
      _ = N*b*∑ α,‖cs α‖^2 := by
          rw [← mul_sum,sum_sp i (fun α => ‖cs α‖^2),sum_comm]
      _ ≤ N*b*∑ α,‖c α‖^2 := by
          rcases isEmpty_or_nonempty B with hB|hB
          · haveI : IsEmpty (Fin j → B) := ⟨fun f => hB.false (f i)⟩
            simp
          have hb0 : 0 ≤ (N:ℝ)*b := mul_nonneg (Nat.cast_nonneg _)
            ((sum_nonneg fun _ _ => sq_nonneg _).trans (hb (Classical.arbitrary B)))
          refine mul_le_mul_of_nonneg_left (sum_le_sum fun α _ => ?_) hb0
          simp only [cs]; split_ifs <;> simp
  calc ∑ t ∈ univ.filter (fun t : Fin j → J => t i ∈ L),Complex.normSq (∑ α,c α*prodVec e α t)
      ≤ ∑ t ∈ univ.filter (fun t : Fin j → J => t i ∈ L),(2*Complex.normSq (∑ α,cs α*prodVec e α t)+
          2*Complex.normSq (∑ α,cb α*prodVec e α t)) := by
        refine sum_le_sum fun t _ => ?_
        rw [hsplit t]
        set a := ∑ α,cs α*prodVec e α t
        set b' := ∑ α,cb α*prodVec e α t
        rw [← Complex.sq_norm,← Complex.sq_norm,← Complex.sq_norm]
        nlinarith [norm_add_le a b',norm_nonneg a,norm_nonneg b',norm_nonneg (a+b'),sq_nonneg (‖a‖-‖b'‖)]
    _ = 2*∑ t ∈ univ.filter (fun t : Fin j → J => t i ∈ L),Complex.normSq (∑ α,cs α*prodVec e α t)+
          2*∑ t ∈ univ.filter (fun t : Fin j → J => t i ∈ L),Complex.normSq (∑ α,cb α*prodVec e α t) := by
        rw [sum_add_distrib,mul_sum,mul_sum]
    _ ≤ 2*(N*b*∑ α,‖c α‖^2)+2*(1/δ^2*∑ α,‖((Ω α:ℝ):ℂ)*c α‖^2) := by gcongr
    _ = _ := by simp only [Ω]; ring

end

end SlabHeat3D.ProdBasis
