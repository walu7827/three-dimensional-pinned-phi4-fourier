import SlabHeat3D.M4SelOneOld
import SlabHeat3D.M4TwoStep
import SlabHeat3D.M4SlotPerm

/-!
# M4: one new and one old leg read on the slab, through the previous level

growing.tex, proof of le:gr-identities: "When one new and one old leg are read and `i>0`, reading
the rise leg and the old leg at the previous level gains `n^{-1/2}` (Lemma twoleg)."

One insertion term of the rise of `Y`, propagated for the time `τ`, read at a new slot `σk₁` by a
column `b₀` and at an old slot `σ(m+3)` by the column `b^{p}_{τ₁(i)}`: the propagation moves onto
the two columns, the read new leg gives the entry `K_{il}=a_l·e^{τC}b₀(i)` towards its base site
`l`, and at the offset `z=l-i` the remaining reading is the two-leg reading of `Y` at its
momentum slot `p_{i+z}` (time `0`) and the old slot (time `τ`), which `TwoRd` bounds:
`‖D_se^{τ𝖢}E_{σ}riseTen Y‖≤‖K‖_off·P·A·brk(n,0)` (`one_old_slab`).
-/

namespace SlabHeat3D
open Matrix Finset Function FiniteMin Tensor
open scoped BigOperators Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

theorem offCol_mom (B : Matrix I I ℝ) (z : Off n M) (i : I) (h : OffOk i z) :
    offCol B true (offShift z) i=Pi.single (.inr (offTarget i z h)) 1 := by
  unfold offCol offShift
  rw [dif_pos h]
  funext b
  cases b with
  | inl x => simp [siteReadingRow,chartEntry]
  | inr x =>
      simp only [siteReadingRow,if_true,chartEntry,Pi.single_apply,Sum.inr.injEq]
      split_ifs <;> simp_all [eq_comm]

/-- **The readings at one offset are a two-leg reading of the previous tensor**: momentum slot at
`i+z`, the old slot with the same column. -/
theorem one_old_rise {d : ℕ} (Y : SlotArray J (d+1)) (σ : Equiv.Perm (Fin (d+3))) (dd : J) (k1 : Fin 3)
    (m : Fin d) (c : Fin 2 → I → J → ℝ) (B : Matrix I I ℝ) (z : Off n M) :
    ∑ i,(if h : OffOk i z then ‖qReadM (oneOld σ k1 m) (oneOld_inj σ k1 m) dd
        (setColM c 0 fun _ => (Pi.single dd 1 : J → ℝ)) i (riseTen Y σ dd (offTarget i z h))‖^2 else 0) ≤
      ‖readML (prevOne m) (prevOne_inj m) ![fun i => offCol B true (offShift z) i,c 1]
        (WithLp.toLp 2 Y : Ten J (d+1))‖^2 := by
  rw [← sum_norm_qReadM (prevOne m) (prevOne_inj m) dd]
  refine sum_le_sum fun i _ => ?_
  by_cases h : OffOk i z
  · rw [dif_pos h]
    refine le_of_eq (qRead_new_old Y σ dd k1 m _ _ i _ (by simp [setColM]) ?_ (by simp [setColM]))
    simpa using offCol_mom B z i h
  · rw [dif_neg h]; positivity

variable {ν ε : ℝ} (hν : 0<ν) (hε : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one hε hs
local notation "D" => energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs)

theorem rdCol_one_old (τ : ℝ) (p1 : Bool) (τ1 : I → Option I) (z : Off n M) :
    (![fun i => offCol U true (offShift z) i,fun i => mflow (D) τ (offCol U p1 τ1 i)] : Fin 2 → I → J → ℝ)=
      rdCol hν hε hs ![0,τ] ![true,p1] ![offShift z,τ1] := by
  funext k i
  fin_cases k
  · simp [rdCol,mflow_zero]
  · simp [rdCol]

/-- **One new and one old leg on the slab**: the new slot `σk₁` read by `b₀`, the old slot
`σ(m+3)` by `b^{p₁}_{τ₁(i)}`, after the propagation for the time `τ≤T`, is at most
`‖K‖_off·P·A·brk(n,0)` when `K_{il}=a_l·e^{τC}b₀(i)` and the previous tensor has the two-leg
readings `TwoRd(Y,T,A)`. -/
theorem one_old_slab (hn : 0<n) {d : ℕ} (σ : Equiv.Perm (Fin (d+3))) (k1 : Fin 3) (m : Fin d) (dd : J)
    {τ : ℝ} (hτ : 0 ≤ τ) (b0 : I → J → ℝ) (p1 : Bool) (τ1 : I → Option I) (hτ1 : OptInj τ1)
    (Km : Matrix J J ℝ) (hk : ∀ i l,energyPositionRow U⁻¹ l ⬝ᵥ mflow (D) τ (b0 i)=Km (.inl i) (.inl l))
    (Y : SlotArray J (d+1)) {T A : ℝ} (hY : TwoRd hν hε hs (WithLp.toLp 2 Y : Ten J (d+1)) T A)
    (hτT : τ ≤ T) (hA : 0 ≤ A) :
    ‖readML (oneOld σ k1 m) (oneOld_inj σ k1 m) ![b0,fun i => offCol U p1 τ1 i]
        (NormedSpace.exp (τ • cSum (j:=d+3) (D)ᵀ)
          (insJ (riseSlots σ) dd (fun _ l => energyPositionRow U⁻¹ l) (riseTen Y σ dd)))‖ ≤
      offNorm Km*physRowConst ν*(A*brk n 0) := by
  set sJ := riseSlots σ
  have hsJ : Injective sJ := riseSlots_inj σ
  set s := oneOld σ k1 m
  have hs2 : Injective s := oneOld_inj σ k1 m
  set c : Fin 2 → I → J → ℝ := ![b0,fun i => offCol U p1 τ1 i]
  have hu := root_symm (n:=n) (M:=M) hν zero_le_one hε hs
  have hexp := opNorm_exp_le hn hu (((univ : Finset (Fin (d+3))).erase (s 0)).erase (s 1)) hτ
  have e1 := readML_exp_out s hs2 c (D)ᵀ univ (mem_univ _) (mem_univ _) τ dd hexp
    (insJ sJ dd (fun _ l => energyPositionRow U⁻¹ l) (riseTen Y σ dd))
  refine le_trans (le_of_eq_of_le rfl e1) ?_
  set c' : Fin 2 → I → J → ℝ := fun k i => (flowMat (D)ᵀ τ)ᵀ *ᵥ c k i
  have hc'0 : ∀ i,c' 0 i=mflow (D) τ (b0 i) := fun i => flowMat_transpose_mulVec _ _ _
  have hc'1 : ∀ i,c' 1 i=mflow (D) τ (offCol U p1 τ1 i) := fun i => flowMat_transpose_mulVec _ _ _
  obtain ⟨k2,k3,hk3⟩ := fin3_other k1
  set π := perm3 k1 k2 k3 hk3
  rw [← insJ_perm sJ hsJ π,insJ_rev _ (perm_inj sJ hsJ π)]
  have e0 : (sJ ∘ π) 0=s 0 := by simp [π,perm3,s,oneOld,sJ]
  have f1 : (sJ ∘ π) 1=sJ k2 := by simp [π,perm3]
  have f2 : (sJ ∘ π) 2=sJ k3 := by simp [π,perm3]
  rw [e0]
  have hu' : ∀ k',k' ≠ k1 → sJ k' ∉ Set.range s := by
    rintro k' hk' ⟨k,hk''⟩
    fin_cases k
    · exact riseSlots_ne σ hk' hk''.symm
    · exact rest_ne_slots σ m k' hk''
  have hP := physRowConst_nonneg ν
  have hL : ∀ l,energyPositionRow U⁻¹ l ⬝ᵥ energyPositionRow U⁻¹ l ≤ physRowConst ν := fun l => by
    rw [← position_site_row]; exact site_row_length hν hε hs false l
  have hbrk := brk_nonneg n (le_refl (0:ℝ))
  have key := one_old_off s hs2 dd (u0:=(sJ ∘ π) 1) (u1:=(sJ ∘ π) 2) (by rw [f1]; exact hu' k2 hk3.1.symm)
    (by rw [f2]; exact hu' k3 hk3.2.1.symm) c' _ _ _ (riseTen Y σ dd) Km
    (fun i l => by rw [hc'0]; exact hk i l) hL hL (mul_nonneg hA hbrk) (fun z => ?_)
  · refine key.trans (le_of_eq ?_)
    rw [Real.sqrt_mul_self hP]
  · refine (one_old_rise Y σ dd k1 m c' U z).trans ?_
    have ec : (![fun i => offCol U true (offShift z) i,c' 1] : Fin 2 → I → J → ℝ)=
        rdCol hν hε hs ![0,τ] ![true,p1] ![offShift z,τ1] := by
      rw [← rdCol_one_old hν hε hs τ p1 τ1 z,show c' 1=fun i => mflow (D) τ (offCol U p1 τ1 i) from funext hc'1]
    rw [ec]
    refine pow_le_pow_left₀ (norm_nonneg _) (hY (prevOne m) (prevOne_inj m) 0 ![0,τ] le_rfl
      (fun k => by fin_cases k <;> simp [hτ]) (fun k => by fin_cases k <;> simp [hτT,hτ.trans hτT])
      ![true,p1] ![offShift z,τ1] (fun k => by fin_cases k <;> simp [offShift_inj z,hτ1])) 2

end

end SlabHeat3D
