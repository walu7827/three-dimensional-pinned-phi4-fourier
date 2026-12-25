import SlabHeat3D.M4SelOff

/-!
# M4: the offset norm of a product

growing.tex, proof of le:gr-identities: the propagated column of the third new leg is expanded
in the reading rows with coefficients `m_{il}` that decay in the distance, and the relative
offsets are enumerated. The coefficients are entries of products of the chart, the propagation
and the drift, so we use `‖AB‖_off≤‖A‖_off‖B‖_off` (`offNorm_mul`): an offset from `x` to `x+z`
through `y=x+z_1` leaves the offset `z⊖z_1` from `y`, independent of `x` (`offSub_eq`).
-/

namespace SlabHeat3D
open Matrix Finset Function
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

/-- The offset `z⊖z_1`, when it is one. -/
def offSub (z z1 : Off n M) : Option (Off n M) :=
  if h : z1.1.val ≤ z.1.val+n ∧ z.1.val+n-z1.1.val ≤ 2*n then
    some (⟨z.1.val+n-z1.1.val,by omega⟩,z.2-z1.2) else none

omit [NeZero M] in
theorem offSub_inj (z1 : Off n M) {z z' w : Off n M} (h : offSub z z1=some w) (h' : offSub z' z1=some w) :
    z=z' := by
  unfold offSub at h h'
  split_ifs at h h' with ha hb
  simp only [Option.some.injEq] at h h'
  rw [← h'] at h
  simp only [Prod.mk.injEq,Fin.mk.injEq,sub_left_inj] at h
  exact Prod.ext (Fin.ext (by omega)) h.2

omit [NeZero M] in
theorem offSub_eq (x : I) (z z1 : Off n M) (h : OffOk x z) (h1 : OffOk x z1) :
    offSub z z1=some (offOf (offTarget x z1 h1) (offTarget x z h)) := by
  obtain ⟨a1,a2⟩ := h; obtain ⟨b1,b2⟩ := h1
  have hz := z.1.isLt; have hz1 := z1.1.isLt
  have ht : (((x.1.val:ℤ)+z.1.val-n).toNat:ℤ)=(x.1.val:ℤ)+z.1.val-n := Int.toNat_of_nonneg a1
  have hy : (((x.1.val:ℤ)+z1.1.val-n).toNat:ℤ)=(x.1.val:ℤ)+z1.1.val-n := Int.toNat_of_nonneg b1
  unfold offSub
  rw [dif_pos (by omega)]
  simp only [Option.some.injEq]
  unfold offOf offTarget
  refine Prod.ext (Fin.ext ?_) ?_
  · show z.1.val+n-z1.1.val=((x.1.val:ℤ)+z.1.val-n).toNat+n-((x.1.val:ℤ)+z1.1.val-n).toNat
    omega
  · show z.2-z1.2=(x.2+z.2)-(x.2+z1.2)
    abel

omit [NeZero M] in
/-- At most one `a` is sent to each `b`. -/
theorem sum_opt_le {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β] (f : α → Option β)
    (hf : ∀ a a' b,f a=some b → f a'=some b → a=a') (F : β → ℝ) (hF : ∀ b,0 ≤ F b) :
    ∑ a,((f a).elim 0 F) ≤ ∑ b,F b := by
  classical
  have e : ∀ a,((f a).elim 0 F)=∑ b,if f a=some b then F b else 0 := by
    intro a
    cases h : f a with
    | none => simp
    | some b => simp
  simp_rw [e]
  rw [sum_comm]
  refine sum_le_sum fun b _ => ?_
  rw [← sum_filter]
  by_cases hb : ∃ a,f a=some b
  · obtain ⟨a,ha⟩ := hb
    have : univ.filter (fun a' => f a'=some b)={a} := by
      ext a'; simp only [mem_filter,mem_univ,true_and,mem_singleton]
      exact ⟨fun h => hf a' a b h ha,fun h => h ▸ ha⟩
    rw [this,sum_singleton]
  · have : univ.filter (fun a' => f a'=some b)=∅ := by
      ext a'; simp only [mem_filter,mem_univ,true_and,Finset.notMem_empty,iff_false]
      exact fun h => hb ⟨a',h⟩
    rw [this,sum_empty]; exact hF b

/-- The sup over base sites of `offEntry`. -/
abbrev offSup (A : Matrix J J ℝ) (σ σ' : Bool) (z : Off n M) : ℝ :=
  univ.sup' univ_nonempty fun x : I => offEntry A σ σ' x z

/-- **One entry of a product, by offsets.** -/
theorem offEntry_mul_le (A B : Matrix J J ℝ) (σ σ'' : Bool) (x : I) (z : Off n M) :
    offEntry (A*B) σ σ'' x z ≤ ∑ σ' : Bool,∑ z1 : Off n M,offSup A σ σ' z1*
      ((offSub z z1).elim 0 (offSup B σ' σ'')) := by
  have hnn : ∀ (C : Matrix J J ℝ) σ σ' z,0 ≤ offSup C σ σ' z := fun C σ σ' z => sup_off_nonneg C σ σ' z
  have hm : ∀ σ' z1,0 ≤ offSup A σ σ' z1*((offSub z z1).elim 0 (offSup B σ' σ'')) := by
    intro σ' z1
    refine mul_nonneg (hnn _ _ _ _) ?_
    cases offSub z z1 with
    | none => exact le_refl _
    | some z2 => exact hnn _ _ _ _
  unfold offEntry
  split_ifs with h
  · rw [Matrix.mul_apply,coord_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun σ' _ => ?_)
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [sum_off x]
    refine sum_le_sum fun z1 _ => ?_
    split_ifs with h1
    · rw [abs_mul,offSub_eq x z z1 h h1]
      refine mul_le_mul ?_ ?_ (abs_nonneg _) (hnn _ _ _ _)
      · have : offEntry A σ σ' x z1=|A (coordAt σ x) (coordAt σ' (offTarget x z1 h1))| := by
          unfold offEntry; exact dif_pos h1
        rw [← this]; exact offEntry_le_sup A σ σ' x z1
      · show _ ≤ offSup B σ' σ'' _
        rw [← offEntry_offOf]
        exact offEntry_le_sup B σ' σ'' _ _
    · exact hm σ' z1
  · exact sum_nonneg fun σ' _ => sum_nonneg fun z1 _ => hm σ' z1

/-- **`‖AB‖_off≤‖A‖_off‖B‖_off`.** -/
theorem offNorm_mul (A B : Matrix J J ℝ) : offNorm (A*B) ≤ offNorm A*offNorm B := by
  classical
  have hnn : ∀ (C : Matrix J J ℝ) σ σ' z,0 ≤ offSup C σ σ' z := fun C σ σ' z => sup_off_nonneg C σ σ' z
  set T : Bool → Bool → Off n M → Off n M → ℝ := fun σ'' σ' z z1 =>
    (offSub z z1).elim 0 (offSup B σ' σ'')
  have hT : ∀ σ'' σ' z1,∑ z,T σ'' σ' z z1 ≤ ∑ z2,offSup B σ' σ'' z2 := fun σ'' σ' z1 =>
    sum_opt_le (fun z => offSub z z1) (fun a a' b h h' => offSub_inj z1 h h') (fun z2 => offSup B σ' σ'' z2)
      (fun z2 => hnn B σ' σ'' z2)
  have hT0 : ∀ σ'' σ' z z1,0 ≤ T σ'' σ' z z1 := by
    intro σ'' σ' z z1; simp only [T]
    cases offSub z z1 with
    | none => exact le_refl _
    | some z2 => exact hnn _ _ _ _
  calc offNorm (A*B)
      ≤ ∑ σ : Bool,∑ σ'' : Bool,∑ z : Off n M,∑ σ' : Bool,∑ z1 : Off n M,offSup A σ σ' z1*T σ'' σ' z z1 := by
        unfold offNorm
        refine sum_le_sum fun σ _ => sum_le_sum fun σ'' _ => sum_le_sum fun z _ => ?_
        exact sup'_le _ _ fun x _ => offEntry_mul_le A B σ σ'' x z
    _ = ∑ σ : Bool,∑ σ' : Bool,∑ z1 : Off n M,offSup A σ σ' z1*∑ σ'' : Bool,∑ z : Off n M,T σ'' σ' z z1 := by
        refine sum_congr rfl fun σ _ => ?_
        simp_rw [mul_sum]
        have e1 : ∀ σ'' : Bool,(∑ z : Off n M,∑ σ' : Bool,∑ z1 : Off n M,offSup A σ σ' z1*T σ'' σ' z z1)=
            ∑ σ' : Bool,∑ z1 : Off n M,∑ z : Off n M,offSup A σ σ' z1*T σ'' σ' z z1 := fun σ'' => by
          rw [sum_comm]; exact sum_congr rfl fun σ' _ => sum_comm
        simp_rw [e1]
        rw [sum_comm]
        exact sum_congr rfl fun σ' _ => sum_comm
    _ ≤ ∑ σ : Bool,∑ σ' : Bool,∑ z1 : Off n M,offSup A σ σ' z1*offNorm B := by
        refine sum_le_sum fun σ _ => sum_le_sum fun σ' _ => sum_le_sum fun z1 _ => ?_
        refine mul_le_mul_of_nonneg_left ?_ (hnn _ _ _ _)
        calc ∑ σ'' : Bool,∑ z : Off n M,T σ'' σ' z z1 ≤ ∑ σ'' : Bool,∑ z2 : Off n M,offSup B σ' σ'' z2 :=
              sum_le_sum fun σ'' _ => hT σ'' σ' z1
          _ ≤ offNorm B := by
              unfold offNorm
              exact single_le_sum (f:=fun σ : Bool => ∑ σ'' : Bool,∑ z : Off n M,offSup B σ σ'' z)
                (fun σ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => hnn _ _ _ _) (mem_univ σ')
    _ = offNorm A*offNorm B := by
        unfold offNorm
        simp only [sum_mul]

/-- **The cost of an exponentially decaying matrix**: `|A_{bc}|≤Le^{-μ·dist}` gives
`‖A‖_off≤4L(2(1+1/μ))³`. -/
theorem offNorm_decay (A : Matrix J J ℝ) {L μ : ℝ} (hL : 0 ≤ L) (hμ : 0<μ)
    (h : ∀ b c,|A b c| ≤ L*Real.exp (-μ*coordDist b c)) : offNorm A ≤ 4*(L*(2*(1+1/μ))^3) := by
  have hpt : ∀ σ σ' x z,offEntry A σ σ' x z ≤ L*Real.exp (-μ*offLen z) := by
    intro σ σ' x z
    unfold offEntry
    split_ifs with hz
    · have := h (coordAt σ x) (coordAt σ' (offTarget x z hz))
      rwa [offLen_dist x z hz σ σ'] at this
    · positivity
  have hsum : ∑ z : Off n M,L*Real.exp (-μ*offLen z) ≤ L*(2*(1+1/μ))^3 := by
    rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (offLen_sum hμ) hL
  unfold offNorm
  calc ∑ σ : Bool,∑ σ' : Bool,∑ z : Off n M,univ.sup' univ_nonempty (fun x : I => offEntry A σ σ' x z)
      ≤ ∑ σ : Bool,∑ σ' : Bool,∑ z : Off n M,L*Real.exp (-μ*offLen z) :=
        sum_le_sum fun σ _ => sum_le_sum fun σ' _ => sum_le_sum fun z _ => sup'_le _ _ fun x _ => hpt σ σ' x z
    _ = 4*∑ z : Off n M,L*Real.exp (-μ*offLen z) := by simp; ring
    _ ≤ _ := by linarith

/-- **The chart of a local matrix is local.** -/
theorem chart_off (B : Matrix I I ℝ) {L t : ℝ} (ht : 0<t)
    (h : ∀ i j,|B i j| ≤ L*Real.exp (-t*slabDistance i j)) :
    offNorm (chartEntry B : Matrix J J ℝ) ≤ 4*(max L 1*(2*(1+1/t))^3) := by
  refine offNorm_decay _ (le_max_of_le_right zero_le_one) ht fun b c => ?_
  have hm : L ≤ max L 1 := le_max_left _ _
  cases b with
  | inl i =>
      cases c with
      | inl j =>
          have := h i j
          simp only [chartEntry,coordDist,coordSite,Sum.elim_inl,id]
          exact this.trans (mul_le_mul_of_nonneg_right hm (Real.exp_pos _).le)
      | inr j => simp only [chartEntry,abs_zero]; positivity
  | inr i =>
      cases c with
      | inl j => simp only [chartEntry,abs_zero]; positivity
      | inr j =>
          simp only [chartEntry]
          split_ifs with hij
          · subst hij
            rw [coordDist_self,mul_zero,Real.exp_zero,mul_one,abs_one]; exact le_max_right _ _
          · rw [abs_zero]; positivity

end
end SlabHeat3D
