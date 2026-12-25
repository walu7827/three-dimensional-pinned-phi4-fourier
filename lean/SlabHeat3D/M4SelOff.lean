import SlabHeat3D.M4WeakRead
import SlabHeat3D.M4OffNorm

/-!
# M4: three-leg readings of the test at fixed offsets

growing.tex, proof of le:gr-identities: "When a same-degree first-order term reads and returns two
position legs, at least one remaining new leg sits at a fixed offset from the same base point, and
Lemma gr-weak pays `n^{-1/2}` times a coarse factor. Fixing the base point, … relative offsets … are
enumerated." Here the enumeration: the sites `i` around a base site `l` are the offsets `z`
(`sum_off`), the partial shift `l↦l+z` is injective where defined (`offShift_inj`), and for fixed
offsets a weighted pairing of the three-leg readings with a family `ζ_l` is at most
`sup|w|·‖ζ‖·d(h)` (`off_read_pair`).
-/

namespace SlabHeat3D
open Matrix Finset Function FiniteMin Tensor
open scoped BigOperators Matrix InnerProductSpace
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

/-- The validity of the offset `z` at `x`. -/
def OffOk (x : I) (z : Off n M) : Prop := 0 ≤ (x.1.val:ℤ)+z.1.val-n ∧ (x.1.val:ℤ)+z.1.val-n ≤ n

instance (x : I) (z : Off n M) : Decidable (OffOk x z) := by unfold OffOk; infer_instance

/-- The partial shift `x↦x+z`, zero outside the slab. -/
def offShift (z : Off n M) (x : I) : Option I := if h : OffOk x z then some (offTarget x z h) else none

omit [NeZero M] in
theorem offOk_offOf (x y : I) : OffOk x (offOf x y) := by
  unfold OffOk offOf
  have : x.1.val ≤ n := Nat.lt_succ_iff.mp x.1.isLt
  have hy : y.1.val ≤ n := Nat.lt_succ_iff.mp y.1.isLt
  push_cast [Nat.sub_add_comm, show x.1.val ≤ y.1.val+n by omega]
  omega

omit [NeZero M] in
theorem offTarget_offOf (x y : I) : offTarget x (offOf x y) (offOk_offOf x y)=y := by
  have h1 : (x.1.val:ℤ)+((y.1.val+n-x.1.val:ℕ):ℤ)-n=y.1.val := by
    have : x.1.val ≤ n := Nat.lt_succ_iff.mp x.1.isLt
    push_cast [Nat.sub_add_comm, show x.1.val ≤ y.1.val+n by omega]; ring
  unfold offTarget offOf
  apply Prod.ext
  · apply Fin.ext
    show (((x.1.val:ℤ)+((y.1.val+n-x.1.val:ℕ):ℤ)-n).toNat)=y.1.val
    rw [h1]; simp
  · simp

omit [NeZero M] in
theorem offOf_offTarget (x : I) (z : Off n M) (h : OffOk x z) : offOf x (offTarget x z h)=z := by
  unfold offOf offTarget
  have hz := z.1.isLt
  have hx : x.1.val ≤ n := Nat.lt_succ_iff.mp x.1.isLt
  obtain ⟨h1,h2⟩ := h
  apply Prod.ext
  · apply Fin.ext
    show ((x.1.val:ℤ)+z.1.val-n).toNat+n-x.1.val=z.1.val
    have : (((x.1.val:ℤ)+z.1.val-n).toNat:ℤ)=(x.1.val:ℤ)+z.1.val-n := Int.toNat_of_nonneg h1
    omega
  · simp

omit [NeZero M] in
theorem offShift_inj (z : Off n M) : OptInj (offShift z) := by
  intro x x' y hx hx'
  unfold offShift at hx hx'
  split_ifs at hx hx' with h h'
  · simp only [Option.some.injEq] at hx hx'
    have e1 := offOf_offTarget x z h
    have e2 := offOf_offTarget x' z h'
    rw [hx] at e1; rw [hx'] at e2
    exact offOf_inj_left y (e1.trans e2.symm)

/-- **Sites around a base site are offsets.** -/
theorem sum_off (x : I) (F : I → ℝ) :
    ∑ y,F y=∑ z : Off n M,(if h : OffOk x z then F (offTarget x z h) else 0) := by
  classical
  set G : Off n M → ℝ := fun z => if h : OffOk x z then F (offTarget x z h) else 0
  have hG : ∀ y,G (offOf x y)=F y := fun y => by
    simp only [G,dif_pos (offOk_offOf x y),offTarget_offOf]
  have hz : ∀ z ∉ univ.image (offOf x),G z=0 := fun z hz => by
    simp only [G]
    split_ifs with h
    · exact absurd (mem_image.2 ⟨_,mem_univ _,offOf_offTarget x z h⟩) hz
    · rfl
  rw [← sum_subset (subset_univ _) (fun z _ h => hz z h),sum_image (fun a _ b _ e => offOf_inj_right x e)]
  exact sum_congr rfl fun y _ => (hG y).symm

/-- **One offset pattern, Cauchy–Schwarz**: `|∑_{l,ρ}w_lζ_l(ρ)(D_Ih)(l,ρ)|≤sup|w|·‖ζ‖·d(h)`. -/
theorem off_read_pair (B : Matrix I I ℝ) {j : ℕ} (sl : Fin 3 → Fin j) (hsl : Injective sl) (p : Fin 3 → Bool)
    (τ : Fin 3 → I → Option I) (hτ : ∀ k,OptInj (τ k)) (h : Ten J j) (w : I → ℝ) {W : ℝ}
    (hw : ∀ l,|w l| ≤ W) (ζ : I → (Rest sl → J) → ℝ) :
    |∑ l,w l*∑ ρ,ζ l ρ*read3 sl hsl (fun k i => offCol B (p k) (τ k) i) h (l,ρ)| ≤
      W*Real.sqrt (∑ l,∑ ρ,ζ l ρ^2)*dRead B h := by
  have hW : 0 ≤ W := (abs_nonneg _).trans (hw (Classical.arbitrary I))
  set R := fun q : I × (Rest sl → J) => read3 sl hsl (fun k i => offCol B (p k) (τ k) i) h q
  set f : I × (Rest sl → J) → ℝ := fun q => w q.1*ζ q.1 q.2
  have e : (∑ l,w l*∑ ρ,ζ l ρ*R (l,ρ))=∑ q : I × (Rest sl → J),f q*R q := by
    rw [Fintype.sum_prod_type (fun q : I × (Rest sl → J) => f q*R q)]
    exact sum_congr rfl fun l _ => by rw [mul_sum]; exact sum_congr rfl fun ρ _ => by simp only [f]; ring
  rw [e]
  have e2 : ⟪(WithLp.toLp 2 f : EuclideanSpace ℝ (I × (Rest sl → J))),WithLp.toLp 2 R⟫_ℝ=
      ∑ q : I × (Rest sl → J),f q*R q := by
    simp only [PiLp.inner_apply,RCLike.inner_apply,conj_trivial]; exact sum_congr rfl fun q _ => mul_comm _ _
  have nR : ‖(WithLp.toLp 2 R : EuclideanSpace ℝ (I × (Rest sl → J)))‖ ≤ dRead B h :=
    read_le_dRead B sl hsl p τ hτ h
  have nw : ‖(WithLp.toLp 2 f : EuclideanSpace ℝ (I × (Rest sl → J)))‖ ≤ W*Real.sqrt (∑ l,∑ ρ,ζ l ρ^2) := by
    rw [EuclideanSpace.norm_eq,← Real.sqrt_sq hW,← Real.sqrt_mul (sq_nonneg _)]
    apply Real.sqrt_le_sqrt
    rw [Fintype.sum_prod_type (fun q : I × (Rest sl → J) => ‖f q‖^2),mul_sum]
    refine sum_le_sum fun l _ => ?_
    rw [mul_sum]
    refine sum_le_sum fun ρ _ => ?_
    simp only [f,Real.norm_eq_abs,sq_abs,mul_pow]
    exact mul_le_mul_of_nonneg_right (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hw l) 2) (sq_nonneg _)
  rw [← e2]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul nw nR (norm_nonneg _) (by positivity))

theorem read3_congr_cols {ι ι' : Type*} {j : ℕ} (sl : Fin 3 → Fin j) (hsl : Injective sl)
    (c : Fin 3 → ι → J → ℝ) (c' : Fin 3 → ι' → J → ℝ) (i : ι) (i' : ι') (hc : ∀ k,c k i=c' k i')
    (K : Ten J j) (ρ : Rest sl → J) : read3 sl hsl c K (i,ρ)=read3 sl hsl c' K (i',ρ) := by
  simp only [read3,hc]

theorem offEntry_le_sup (A : Matrix J J ℝ) (σ σ' : Bool) (x : I) (z : Off n M) :
    offEntry A σ σ' x z ≤ univ.sup' univ_nonempty fun x : I => offEntry A σ σ' x z :=
  le_sup' (fun x : I => offEntry A σ σ' x z) (mem_univ x)

theorem sup_off_nonneg (A : Matrix J J ℝ) (σ σ' : Bool) (z : Off n M) :
    0 ≤ univ.sup' univ_nonempty fun x : I => offEntry A σ σ' x z :=
  (offEntry_nonneg A σ σ' (Classical.arbitrary I) z).trans (offEntry_le_sup A σ σ' _ z)

set_option maxHeartbeats 1000000 in
/-- **The two-new-leg pairing, all offsets**: with the reading sites `i` and the expansion
coordinates `q` of the third column around the base site `l`,
`|∑_{l,i,q}W_{l,i}G_{l,q}⟨ζ_l,D_{(i,i,q)}h⟩|≤‖W‖_{\rm off}‖G‖_{\rm off}‖ζ‖d(h)`. -/
theorem off_pair_all (B : Matrix I I ℝ) {j : ℕ} (sl : Fin 3 → Fin j) (hsl : Injective sl) (h : Ten J j)
    (Wm Gm : Matrix J J ℝ) (ζ : I → (Rest sl → J) → ℝ) :
    |∑ l,∑ i,∑ q,Wm (.inl l) (.inl i)*Gm (.inl l) q*∑ ρ,ζ l ρ*
        read3 sl hsl (fun k (_ : Unit) => ![chartEntry B⁻¹ (.inl i),chartEntry B⁻¹ (.inl i),chartEntry B⁻¹ q] k) h ((),ρ)| ≤
      offNorm Wm*offNorm Gm*Real.sqrt (∑ l,∑ ρ,ζ l ρ^2)*dRead B h := by
  classical
  set T : I → I → J → ℝ := fun l i q => ∑ ρ,ζ l ρ*
    read3 sl hsl (fun k (_ : Unit) => ![chartEntry B⁻¹ (.inl i),chartEntry B⁻¹ (.inl i),chartEntry B⁻¹ q] k) h ((),ρ)
  set SW : Off n M → ℝ := fun z => univ.sup' univ_nonempty fun x : I => offEntry Wm false false x z
  set SG : Bool → Off n M → ℝ := fun σ z => univ.sup' univ_nonempty fun x : I => offEntry Gm false σ x z
  -- the weight of one offset pattern
  set w : Off n M → Bool → Off n M → I → ℝ := fun z1 σ z2 l =>
    if h1 : OffOk l z1 then if h2 : OffOk l z2 then
      Wm (.inl l) (.inl (offTarget l z1 h1))*Gm (.inl l) (coordAt σ (offTarget l z2 h2)) else 0 else 0
  have hw : ∀ z1 σ z2 l,|w z1 σ z2 l| ≤ SW z1*SG σ z2 := by
    intro z1 σ z2 l
    simp only [w]
    split_ifs with h1 h2
    · rw [abs_mul]
      refine mul_le_mul ?_ ?_ (abs_nonneg _) (sup_off_nonneg _ _ _ _)
      · have e1 : offEntry Wm false false l z1=|Wm (.inl l) (.inl (offTarget l z1 h1))| := by
          unfold offEntry; exact dif_pos h1
        rw [← e1]; exact offEntry_le_sup Wm false false l z1
      · have e2 : offEntry Gm false σ l z2=|Gm (.inl l) (coordAt σ (offTarget l z2 h2))| := by
          unfold offEntry; exact dif_pos h2
        rw [← e2]; exact offEntry_le_sup Gm false σ l z2
    · simp only [abs_zero]; exact mul_nonneg (sup_off_nonneg _ _ _ _) (sup_off_nonneg _ _ _ _)
    · simp only [abs_zero]; exact mul_nonneg (sup_off_nonneg _ _ _ _) (sup_off_nonneg _ _ _ _)
  -- the reading of one offset pattern
  set p : Bool → Fin 3 → Bool := fun σ => ![false,false,σ]
  set τ : Off n M → Off n M → Fin 3 → I → Option I := fun z1 z2 => ![offShift z1,offShift z1,offShift z2]
  have hτ : ∀ z1 z2 k,OptInj (τ z1 z2 k) := fun z1 z2 k => by
    fin_cases k <;> simp only [τ] <;> exact offShift_inj _
  -- reindexing
  have reidx : ∀ l,(∑ i,∑ q,Wm (.inl l) (.inl i)*Gm (.inl l) q*T l i q)=
      ∑ z1 : Off n M,∑ σ : Bool,∑ z2 : Off n M,w z1 σ z2 l*∑ ρ,ζ l ρ*
        read3 sl hsl (fun k i => offCol B (p σ k) (τ z1 z2 k) i) h (l,ρ) := by
    intro l
    rw [sum_off l]
    refine sum_congr rfl fun z1 _ => ?_
    by_cases h1 : OffOk l z1
    · rw [dif_pos h1,coord_sum]
      refine sum_congr rfl fun σ _ => ?_
      rw [sum_off l]
      refine sum_congr rfl fun z2 _ => ?_
      by_cases h2 : OffOk l z2
      · simp only [dif_pos h2,w,dif_pos h1,T]
        congr 1
        refine sum_congr rfl fun ρ _ => ?_
        congr 1
        refine read3_congr_cols sl hsl _ _ _ _ (fun k => ?_) h ρ
        fin_cases k <;> simp [offCol,τ,p,offShift,dif_pos h1,dif_pos h2,siteReadingRow,coordAt]
      · rw [dif_neg h2]
        have : w z1 σ z2 l=0 := by simp only [w]; rw [dif_pos h1,dif_neg h2]
        rw [this,zero_mul]
    · rw [dif_neg h1]
      have : ∀ σ z2,w z1 σ z2 l=0 := fun σ z2 => by simp only [w]; rw [dif_neg h1]
      simp only [this,zero_mul,sum_const_zero]
  refine (le_of_eq (congrArg abs (sum_congr rfl fun l _ => reidx l))).trans ?_
  rw [sum_comm]
  simp_rw [show ∀ z1 : Off n M,(∑ l : I,∑ σ : Bool,∑ z2 : Off n M,w z1 σ z2 l*∑ ρ,ζ l ρ*
        read3 sl hsl (fun k i => offCol B (p σ k) (τ z1 z2 k) i) h (l,ρ))=
      ∑ σ : Bool,∑ z2 : Off n M,∑ l : I,w z1 σ z2 l*∑ ρ,ζ l ρ*
        read3 sl hsl (fun k i => offCol B (p σ k) (τ z1 z2 k) i) h (l,ρ) from fun z1 => by
    rw [sum_comm]; exact sum_congr rfl fun σ _ => sum_comm]
  set Q := Real.sqrt (∑ l,∑ ρ,ζ l ρ^2)*dRead B h
  have hQ : 0 ≤ Q := mul_nonneg (Real.sqrt_nonneg _) (Real.iSup_nonneg fun _ => by split_ifs <;> positivity)
  have one : ∀ z1 σ z2,|∑ l : I,w z1 σ z2 l*∑ ρ,ζ l ρ*
      read3 sl hsl (fun k i => offCol B (p σ k) (τ z1 z2 k) i) h (l,ρ)| ≤ SW z1*SG σ z2*Q := fun z1 σ z2 => by
    have := off_read_pair B sl hsl (p σ) (τ z1 z2) (hτ z1 z2) h (w z1 σ z2) (hw z1 σ z2) ζ
    simp only [Q]; linarith
  have hSWsum : ∑ z1,SW z1 ≤ offNorm Wm := by
    unfold offNorm
    refine le_trans ?_ (single_le_sum (f:=fun σ : Bool => ∑ σ' : Bool,∑ z : Off n M,univ.sup' univ_nonempty
      fun x : I => offEntry Wm σ σ' x z) (fun σ _ => sum_nonneg fun σ' _ => sum_nonneg fun z _ =>
        sup_off_nonneg _ _ _ _) (mem_univ false))
    exact single_le_sum (f:=fun σ' : Bool => ∑ z : Off n M,univ.sup' univ_nonempty fun x : I => offEntry Wm false σ' x z)
      (fun σ' _ => sum_nonneg fun z _ => sup_off_nonneg _ _ _ _) (mem_univ false)
  have hSGsum : ∑ σ,∑ z2,SG σ z2 ≤ offNorm Gm := by
    unfold offNorm
    exact single_le_sum (f:=fun σ : Bool => ∑ σ' : Bool,∑ z : Off n M,univ.sup' univ_nonempty
      fun x : I => offEntry Gm σ σ' x z) (fun σ _ => sum_nonneg fun σ' _ => sum_nonneg fun z _ =>
        sup_off_nonneg _ _ _ _) (mem_univ false)
  calc _ ≤ ∑ z1 : Off n M,∑ σ : Bool,∑ z2 : Off n M,SW z1*SG σ z2*Q := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z1 _ => ?_)
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun σ _ => ?_)
        exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z2 _ => one z1 σ z2)
    _ = (∑ z1,SW z1)*(∑ σ,∑ z2,SG σ z2)*Q := by
        rw [sum_mul,sum_mul]
        refine sum_congr rfl fun z1 _ => ?_
        rw [mul_sum,sum_mul]
        refine sum_congr rfl fun σ _ => ?_
        rw [mul_sum,sum_mul]
    _ ≤ offNorm Wm*offNorm Gm*Q := by
        have h0 : 0 ≤ ∑ z1,SW z1 := sum_nonneg fun _ _ => sup_off_nonneg _ _ _ _
        have h1 : 0 ≤ ∑ σ,∑ z2,SG σ z2 := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sup_off_nonneg _ _ _ _
        gcongr
        exact h0.trans hSWsum
    _ = _ := by simp only [Q]; ring

end
end SlabHeat3D
