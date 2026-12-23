import SlabHeat3D.M4ReadM

/-!
# M4: a three-leg reading through a pair of its legs

graded.tex, proof of le:newest: "If one of the three read legs is old, choose a pair containing
it ...; the third leg is read ... at bounded cost." For three marked slots `s₃` and a pair `e` of
them (the third `k₀`), `∑_q D_{s₃}K(q)²≤L·‖D_{s₃∘e}K‖²` when the columns of the third slot have
squared length at most `L` (`read3_le_two`): the third reading is a Cauchy–Schwarz over its label.
-/

namespace SlabHeat3D.Tensor
open Function Finset

variable {J : Type*} [Fintype J] [DecidableEq J] {j : ℕ}

theorem fin3_cover (k0 : Fin 3) (e : Fin 2 → Fin 3) (he : Injective e) (hk0 : ∀ k,e k ≠ k0) (k : Fin 3) :
    k=k0 ∨ ∃ k',e k'=k := by
  by_contra h
  push Not at h
  have a0 := h.2 0; have a1 := h.2 1
  have b0 := hk0 0; have b1 := hk0 1
  have c01 := he.ne (show (0:Fin 2) ≠ 1 by decide)
  have := (e 0).isLt; have := (e 1).isLt; have := k.isLt; have := k0.isLt
  simp only [ne_eq,Fin.ext_iff] at a0 a1 b0 b1 c01 h
  omega

/-- **A three-leg reading is bounded through a pair of its legs.** -/
theorem read3_le_two {ι : Type*} [Fintype ι] (s3 : Fin 3 → Fin j) (hs3 : Injective s3) (c : Fin 3 → ι → J → ℝ)
    (k0 : Fin 3) (e : Fin 2 → Fin 3) (he : Injective e) (hk0 : ∀ k,e k ≠ k0) {L : ℝ}
    (hL : 0 ≤ L) (hl : ∀ i,∑ x,c k0 i x^2 ≤ L) (d : J) (K : Ten J j) :
    ∑ q : ι × (Rest s3 → J),read3 s3 hs3 c K q^2 ≤
      L*‖readML (s3 ∘ e) (hs3.comp he) (fun k => c (e k)) K‖^2 := by
  set s2 := s3 ∘ e
  have hs2 : Injective s2 := hs3.comp he
  set c2 : Fin 2 → ι → J → ℝ := fun k => c (e k)
  set y : J → Fin 3 → J := fun x => update (fun _ => d) k0 x
  set Q : ι → (Fin j → J) → ℝ := fun i => qReadFun s2 hs2 d c2 i K
  -- the pointwise identity
  have hcov := fin3_cover k0 e he hk0
  have key : ∀ i ρ,read3 s3 hs3 c K (i,ρ)=∑ x,c k0 i x*Q i ((splitE s3 hs3).symm (y x,ρ)) := by
    intro i ρ
    have hQ : ∀ x,Q i ((splitE s3 hs3).symm (y x,ρ))=
        ∑ y2 : Fin 2 → J,(∏ k,c2 k i (y2 k))*K.ofLp ((splitM s2 hs2).symm (y2,
          (splitM s2 hs2 ((splitE s3 hs3).symm (y x,ρ))).2)) := by
      intro x
      have h1 : (splitM s2 hs2 ((splitE s3 hs3).symm (y x,ρ))).1=fun _ => d := by
        funext k
        show (splitM s2 hs2 ((splitE s3 hs3).symm (y x,ρ))).1 k=d
        have := splitM_symm_slot s2 hs2 (splitM s2 hs2 ((splitE s3 hs3).symm (y x,ρ))).1
          (splitM s2 hs2 ((splitE s3 hs3).symm (y x,ρ))).2 k
        rw [Prod.mk.eta,Equiv.symm_apply_apply] at this
        rw [← this]
        show (splitE s3 hs3).symm (y x,ρ) (s3 (e k))=d
        rw [splitE_symm_slot]
        simp [y,hk0 k]
      simp only [Q,qReadFun,h1,if_true,readM]
    simp only [hQ,mul_sum]
    -- reindex the sum over the three labels
    let φ : (Fin 3 → J) → J × (Fin 2 → J) := fun y3 => (y3 k0,y3 ∘ e)
    have hφi : Injective φ := by
      intro a b hab
      simp only [φ,Prod.mk.injEq] at hab
      funext k
      rcases hcov k with rfl|⟨k',rfl⟩
      · exact hab.1
      · exact congrFun hab.2 k'
    have hφ : Bijective φ := by
      rw [Fintype.bijective_iff_injective_and_card]
      refine ⟨hφi,?_⟩
      simp [Fintype.card_prod]; ring
    rw [read3]
    rw [← (Equiv.ofBijective φ hφ).symm.sum_comp]
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y2 _ => ?_
    set y3 := (Equiv.ofBijective φ hφ).symm (x,y2)
    have hy3 : φ y3=(x,y2) := (Equiv.ofBijective φ hφ).apply_symm_apply (x,y2)
    simp only [φ,Prod.mk.injEq] at hy3
    obtain ⟨hx,hy2⟩ := hy3
    have hprod : ∏ k,c k i (y3 k)=c k0 i x*∏ k,c2 k i (y2 k) := by
      rw [Fintype.prod_eq_mul_prod_subtype_ne _ k0,hx]
      congr 1
      have hb : Bijective fun k : Fin 2 => (⟨e k,hk0 k⟩ : {k // k ≠ k0}) := by
        rw [Fintype.bijective_iff_injective_and_card]
        refine ⟨fun a b h => he (congrArg Subtype.val h),?_⟩
        rw [Fintype.card_subtype_compl,Fintype.card_fin,Fintype.card_fin,Fintype.card_unique]
      rw [← (Equiv.ofBijective _ hb).prod_comp]
      refine prod_congr rfl fun k _ => ?_
      simp only [Equiv.ofBijective_apply,c2]
      rw [← hy2]; rfl
    rw [hprod]
    have hlab : (splitE s3 hs3).symm (y3,ρ)=(splitM s2 hs2).symm (y2,
        (splitM s2 hs2 ((splitE s3 hs3).symm (y x,ρ))).2) := by
      funext r
      by_cases hr : r ∈ Set.range s3
      · obtain ⟨k,rfl⟩ := hr
        rw [splitE_symm_slot]
        rcases hcov k with hk|⟨k',rfl⟩
        · rw [hk]
          have hn : s3 k0 ∉ Set.range s2 := by
            rintro ⟨k',hk'⟩; exact hk0 k' (hs3 hk')
          have := splitM_symm_rest s2 hs2 y2 (splitM s2 hs2 ((splitE s3 hs3).symm (y x,ρ))).2 ⟨s3 k0,hn⟩
          rw [this,hx]
          show x=(splitM s2 hs2 ((splitE s3 hs3).symm (y x,ρ))).2 ⟨s3 k0,hn⟩
          have h2 := splitM_symm_rest s2 hs2 (splitM s2 hs2 ((splitE s3 hs3).symm (y x,ρ))).1
            (splitM s2 hs2 ((splitE s3 hs3).symm (y x,ρ))).2 ⟨s3 k0,hn⟩
          rw [Prod.mk.eta,Equiv.symm_apply_apply,splitE_symm_slot] at h2
          rw [← h2]; simp [y]
        · have := splitM_symm_slot s2 hs2 y2 (splitM s2 hs2 ((splitE s3 hs3).symm (y x,ρ))).2 k'
          rw [show s2 k'=s3 (e k') from rfl] at this
          rw [this,← hy2]; rfl
      · have hn : r ∉ Set.range s2 := by rintro ⟨k',hk'⟩; exact hr ⟨e k',hk'⟩
        rw [splitE_symm_rest s3 hs3 y3 ρ ⟨r,hr⟩,
          splitM_symm_rest s2 hs2 y2 _ ⟨r,hn⟩]
        have h2 := splitM_symm_rest s2 hs2 (splitM s2 hs2 ((splitE s3 hs3).symm (y x,ρ))).1
          (splitM s2 hs2 ((splitE s3 hs3).symm (y x,ρ))).2 ⟨r,hn⟩
        rw [Prod.mk.eta,Equiv.symm_apply_apply,splitE_symm_rest s3 hs3 _ ρ ⟨r,hr⟩] at h2
        exact h2
    rw [hlab]; ring
  -- Cauchy–Schwarz over the third label, then the injective relabelling
  have step : ∀ i,∑ ρ : Rest s3 → J,read3 s3 hs3 c K (i,ρ)^2 ≤ L*‖qReadM s2 hs2 d c2 i K‖^2 := by
    intro i
    have h1 : ∀ ρ,read3 s3 hs3 c K (i,ρ)^2 ≤ L*∑ x,Q i ((splitE s3 hs3).symm (y x,ρ))^2 := by
      intro ρ
      rw [key]
      exact (sum_mul_sq_le_sq_mul_sq _ _ _).trans
        (mul_le_mul_of_nonneg_right (hl i) (sum_nonneg fun _ _ => sq_nonneg _))
    refine (sum_le_sum fun ρ _ => h1 ρ).trans ?_
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hL
    have hn : ‖qReadM s2 hs2 d c2 i K‖^2=∑ a,Q i a^2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Q,qReadM_apply,sq_abs]
    rw [hn,sum_splitE s3 hs3 (fun a => Q i a^2)]
    refine sum_le_sum fun ρ _ => ?_
    have hy : Injective y := fun a b h => by
      have := congrFun h k0; simpa [y] using this
    rw [← sum_image (s:=univ) (g:=y) (f:=fun y3 => Q i ((splitE s3 hs3).symm (y3,ρ))^2) (fun a _ b _ h => hy h)]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
  rw [Fintype.sum_prod_type,← sum_norm_qReadM s2 hs2 d,mul_sum]
  exact sum_le_sum fun i _ => step i

end SlabHeat3D.Tensor
