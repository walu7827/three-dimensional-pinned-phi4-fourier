import SlabHeat3D.M4SelSeq

/-!
# M4: the selected drift of the first test grade along the sequence

Read-back item 2 at the grade `i=0` (growing.tex, le:gr-identities, fourth line,
`nε⟨x,O_j𝖯_jZ⟩=0`), the case that `sel_seq` leaves out. The level `Z_0` solves
`Z_0=duh(n𝖢_4-s_0,χnε𝖱_2C+b_0𝒫(Z_0-Z_{0,P}))`; its previous tensor is the two-leg source `C`,
so the window rise has one old leg only. A read pair of two new legs is `rise_two_new`; a read
pair of one new and the old leg is paid, as in the paper ("When a same-degree first-order term
reads and returns two position legs, at least one remaining new leg sits at a fixed offset from
the same base point, and Lemma gr-weak pays `n^{-1/2}`"), by the three-leg reading `d(h)` of the
test at the read new leg, the old leg and one remaining new leg (`rise_one_old1`); two old legs
cannot be read. So the window term carries no two-leg constant of `C`.
-/

namespace SlabHeat3D
open Filter Topology Finset EulerSum Set Matrix Tensor FiniteMin Function
open scoped InnerProductSpace Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false

section offs
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

set_option maxHeartbeats 1000000 in
/-- **`off_pair_all` with a family `ζ_{l,i}` depending on the reading site.** -/
theorem off_pair_all2 (B : Matrix I I ℝ) {j : ℕ} (sl : Fin 3 → Fin j) (hsl : Injective sl) (h : Ten J j)
    (Wm Gm : Matrix J J ℝ) (ζ : I → I → (Rest sl → J) → ℝ) :
    |∑ l,∑ i,∑ q,Wm (.inl l) (.inl i)*Gm (.inl l) q*∑ ρ,ζ l i ρ*
        read3 sl hsl (fun k (_ : Unit) => ![chartEntry B⁻¹ (.inl i),chartEntry B⁻¹ (.inl i),chartEntry B⁻¹ q] k) h ((),ρ)| ≤
      offNorm Wm*offNorm Gm*Real.sqrt (∑ l,∑ i,∑ ρ,ζ l i ρ^2)*dRead B h := by
  classical
  set ζ' : Off n M → I → (Rest sl → J) → ℝ := fun z1 l ρ => if h1 : OffOk l z1 then ζ l (offTarget l z1 h1) ρ else 0
  set T : I → I → J → ℝ := fun l i q => ∑ ρ,ζ l i ρ*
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
      ∑ z1 : Off n M,∑ σ : Bool,∑ z2 : Off n M,w z1 σ z2 l*∑ ρ,ζ' z1 l ρ*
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
      · simp only [dif_pos h2,w,dif_pos h1,T,ζ']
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
  simp_rw [show ∀ z1 : Off n M,(∑ l : I,∑ σ : Bool,∑ z2 : Off n M,w z1 σ z2 l*∑ ρ,ζ' z1 l ρ*
        read3 sl hsl (fun k i => offCol B (p σ k) (τ z1 z2 k) i) h (l,ρ))=
      ∑ σ : Bool,∑ z2 : Off n M,∑ l : I,w z1 σ z2 l*∑ ρ,ζ' z1 l ρ*
        read3 sl hsl (fun k i => offCol B (p σ k) (τ z1 z2 k) i) h (l,ρ) from fun z1 => by
    rw [sum_comm]; exact sum_congr rfl fun σ _ => sum_comm]
  set Q := Real.sqrt (∑ l,∑ i,∑ ρ,ζ l i ρ^2)*dRead B h
  have hQ : 0 ≤ Q := mul_nonneg (Real.sqrt_nonneg _) (Real.iSup_nonneg fun _ => by split_ifs <;> positivity)
  have hζ' : ∀ z1,Real.sqrt (∑ l,∑ ρ,ζ' z1 l ρ^2) ≤ Real.sqrt (∑ l,∑ i,∑ ρ,ζ l i ρ^2) := fun z1 => by
    refine Real.sqrt_le_sqrt (sum_le_sum fun l _ => ?_)
    by_cases h1 : OffOk l z1
    · simp only [ζ',dif_pos h1]
      exact single_le_sum (f:=fun i => ∑ ρ,ζ l i ρ^2) (fun i _ => sum_nonneg fun ρ _ => sq_nonneg _) (mem_univ _)
    · simp only [ζ',dif_neg h1]
      simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,sum_const_zero]
      exact sum_nonneg fun i _ => sum_nonneg fun ρ _ => sq_nonneg _
  have hdR : 0 ≤ dRead B h := Real.iSup_nonneg fun _ => by split_ifs <;> positivity
  have one : ∀ z1 σ z2,|∑ l : I,w z1 σ z2 l*∑ ρ,ζ' z1 l ρ*
      read3 sl hsl (fun k i => offCol B (p σ k) (τ z1 z2 k) i) h (l,ρ)| ≤ SW z1*SG σ z2*Q := fun z1 σ z2 => by
    have := off_read_pair B sl hsl (p σ) (τ z1 z2) (hτ z1 z2) h (w z1 σ z2) (hw z1 σ z2) (ζ' z1)
    have h0 : 0 ≤ SW z1*SG σ z2 := mul_nonneg (sup_off_nonneg _ _ _ _) (sup_off_nonneg _ _ _ _)
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hζ' z1) hdR) h0
    simp only [Q]; nlinarith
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


end offs

section ten1
variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "J" => SlabCoord I

/-- The unit tensor at the reference label. -/
def eD {j : ℕ} (dd : J) : Ten J j := WithLp.toLp 2 fun t => if t=fun _ => dd then (1:ℝ) else 0

omit [Fintype I] [DecidableEq I] in
theorem upd_const_iff {j : ℕ} (dd : J) (r : Fin j) (t : Fin j → J) :
    update t r dd=(fun _ => dd) ↔ t=update (fun _ => dd) r (t r) := by
  constructor
  · intro h; funext s
    by_cases hs : s=r
    · subst hs; simp
    · have := congrFun h s
      rw [update_of_ne hs] at this
      rw [update_of_ne hs,this]
  · intro h; rw [h]; funext s
    by_cases hs : s=r
    · subst hs; simp
    · simp [update_of_ne hs]

theorem norm_colMat_eD {j : ℕ} (dd : J) (v : J → ℝ) (r : Fin j) :
    ‖legOp (colMat dd v) r (eD dd : Ten J j)‖^2=v ⬝ᵥ v := by
  rw [EuclideanSpace.norm_sq_eq]
  have e : ∀ t : Fin j → J,‖(legOp (colMat dd v) r (eD dd : Ten J j)).ofLp t‖^2=
      ∑ x,if t=update (fun _ => dd) r x then v x^2 else 0 := by
    intro t
    rw [legOp_colMat_apply,Real.norm_eq_abs,sq_abs]
    simp only [eD]
    rw [Finset.sum_eq_single (t r)]
    · by_cases h : update t r dd=fun _ => dd
      · rw [if_pos h,if_pos ((upd_const_iff dd r t).1 h)]; ring
      · rw [if_neg h,if_neg (fun h' => h ((upd_const_iff dd r t).2 h'))]; ring
    · intro x _ hx
      rw [if_neg]
      intro h
      apply hx
      have := congrFun h r
      simpa using this.symm
    · simp
  simp only [e]
  rw [sum_comm]
  simp only [sum_ite_eq',Finset.mem_univ,if_true,dotProduct]
  exact sum_congr rfl fun x _ => by ring

/-- **The rise of a two-leg tensor is one inserted column at the old slot.** -/
theorem riseTen1 (Y : SlotArray J (1+1)) (σ : Equiv.Perm (Fin (1+3))) (dd : J) (l : I) :
    riseTen Y σ dd l=legOp (colMat dd fun b => Y (slotCons (.inr l) fun _ => b)) (riseRest σ 0) (eD dd) := by
  refine PiLp.ext fun t => ?_
  rw [legOp_colMat_apply]
  simp only [riseTen,eD]
  have hm : (fun m : Fin 1 => t (riseRest σ m))=fun _ => t (riseRest σ 0) := by
    funext m; rw [Subsingleton.elim m 0]
  rw [hm]
  have hiff : (∀ k : Fin 3,t (riseSlots σ k)=dd) ↔ update t (riseRest σ 0) dd=fun _ => dd := by
    constructor
    · intro h; funext s
      by_cases hs : s=riseRest σ 0
      · subst hs; simp
      · rw [update_of_ne hs]
        by_cases hr : s ∈ Set.range (riseSlots σ)
        · obtain ⟨k,rfl⟩ := hr; exact h k
        · obtain ⟨m,hm⟩ := old_slot σ hr
          exact absurd (by rw [← hm,Subsingleton.elim m 0]) hs
    · intro h k
      have := congrFun h (riseSlots σ k)
      rwa [update_of_ne (rest_ne_slots σ 0 k).symm] at this
  by_cases h : ∀ k : Fin 3,t (riseSlots σ k)=dd
  · rw [if_pos h,if_pos (hiff.1 h),mul_one]
  · rw [if_neg h,if_neg (fun h' => h (hiff.2 h')),mul_zero]

theorem outJ1 (σ : Equiv.Perm (Fin (1+3))) : outJ (riseSlots σ)={riseRest σ 0} := by
  ext r
  simp only [outJ,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
  constructor
  · intro hr
    obtain ⟨m,hm⟩ := old_slot σ hr
    rw [← hm,Subsingleton.elim m 0]
  · rintro rfl ⟨k,hk⟩
    exact rest_ne_slots σ 0 k hk.symm

theorem riseTen1_norm (Y : SlotArray J (1+1)) (σ : Equiv.Perm (Fin (1+3))) (dd : J) :
    ∑ l,(fun b => Y (slotCons (.inr l) fun _ => b)) ⬝ᵥ (fun b => Y (slotCons (.inr l) fun _ => b)) ≤
      ‖(WithLp.toLp 2 Y : Ten J (1+1))‖^2 := by
  refine le_trans (le_of_eq (sum_congr rfl fun l _ => ?_)) (riseTen_norm Y σ dd)
  rw [riseTen1,norm_colMat_eD]

omit [Fintype I] [DecidableEq I] in
theorem vec3_inj {α : Type*} {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : Injective ![a,b,c] := by
  intro x y hxy
  fin_cases x <;> fin_cases y <;> first | rfl | (exfalso; revert hxy; simp [hab,hac,hbc,hab.symm,hac.symm,hbc.symm])

/-- **Moving the old slot into the read triple.** -/
theorem insJ_swap {j : ℕ} {Λ : Type*} [Fintype Λ] {s0 s1 s2 r : Fin j} (h01 : s0 ≠ s1) (h02 : s0 ≠ s2)
    (h12 : s1 ≠ s2) (hr0 : r ≠ s0) (hr1 : r ≠ s1) (hr2 : r ≠ s2) (d : J) (v g : Λ → J → ℝ) (E : Ten J j) :
    insJ ![s0,s1,s2] d (fun _ => v) (fun l => legOp (colMat d (g l)) r E)=
      insJ ![s0,r,s1] d ![v,g,v] (fun l => legOp (colMat d (v l)) s2 E) := by
  unfold insJ
  refine sum_congr rfl fun l _ => ?_
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]
  rw [legOp_swap (colMat d (v l)) (colMat d (v l)) h02 E,legOp_swap (colMat d (g l)) (colMat d (v l)) hr2,
    legOp_swap (colMat d (v l)) (colMat d (v l)) h12,legOp_swap (colMat d (g l)) (colMat d (v l)) hr0]

end ten1
section old1
variable {ν : ℝ}

set_option maxHeartbeats 4000000 in
/-- **One new and the old leg read, for the rise of a two-leg tensor**: the read new leg and the
old leg return the two position legs `a_i`; one of the remaining new legs sits at the base site
`l`, so the pairing is a three-leg reading of the test (`off_pair_all2`),
`|⟨h,𝖣_{σk₁,σ3}(C^T)_qe^{τ𝖢}E_σriseTen Y⟩|≤KΦ(τ)³‖Y‖d(h)`. -/
theorem rise_one_old1 (hν : 0<ν) :
    ∃ K κ μ : ℝ,0 ≤ K ∧ 0 ≤ κ ∧ 0<μ ∧ ∀ (n M : ℕ) [NeZero M] {ε : ℝ} (hε : 0≤ε) (hs : 3*ε<ν^4),0<n →
      ∀ {τ : ℝ},0 ≤ τ → ∀ (σ : Equiv.Perm (Fin (1+3))) (k1 : Fin 3) (m : Fin 1) (q : Fin 2)
        (dd : SlabCoord (Site n M)) (Y : SlotArray (SlabCoord (Site n M)) (1+1))
        (h : Ten (SlabCoord (Site n M)) (1+3)),
      |⟪h, pairD (fun i => energyPositionRow (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹ i)
          (riseSlots σ k1) (riseRest σ m)
          (legOp (energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs))ᵀ (oneOld σ k1 m q)
            (NormedSpace.exp (τ • cSum (j:=1+3) (energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs))ᵀ)
              (insJ (riseSlots σ) dd (fun _ l => energyPositionRow (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹ l)
                (riseTen Y σ dd))))⟫_ℝ| ≤
        K*(4*(Real.exp 1*(2*(2*(τ*κ)/μ+2))^3+(2*(1+2/μ))^3))^3*
          ‖(WithLp.toLp 2 Y : Ten (SlabCoord (Site n M)) (1+1))‖*
          dRead (hartreeEnergyRoot n M hν zero_le_one hε hs) h := by
  obtain ⟨t,ht,L,hL,hdec⟩ := EulerSum.roots_decay215 hν
  obtain ⟨κ,μ,hκ,hμ,hflow⟩ := flow_locality hν
  set Cc := 4*(max L 1*(2*(1+1/t))^3)
  set Cd := 4*(max L 2*(2*(1+1/t))^3)
  have hCc : 0 ≤ Cc := by positivity
  have hCd : 0 ≤ Cd := by positivity
  have hP : 0 ≤ physRowConst ν := physRowConst_nonneg ν
  refine ⟨Cc^4*max Cd 1*physRowConst ν,κ,μ,by positivity,hκ,hμ,fun n M _ ε hε hs hn τ hτ σ k1 m q dd Y h => ?_⟩
  obtain rfl : m=0 := Subsingleton.elim _ _
  set U := hartreeEnergyRoot n M hν zero_le_one hε hs
  set D := energyDriftMatrix U
  set Φ := 4*(Real.exp 1*(2*(2*(τ*κ)/μ+2))^3+(2*(1+2/μ))^3)
  set P := physRowConst ν
  have hu : Uᵀ=U := root_symm hν zero_le_one hε hs
  have hUinv : U*U⁻¹=1 :=
    mul_nonsing_inv _ ((U).isUnit_iff_isUnit_det.mp (physical_energy_root_posDef hν zero_le_one hε hs).isUnit)
  have dU : ∀ i j,|U i j| ≤ L*Real.exp (-t*slabDistance i j) := fun i j => (hdec n M hε hs i j).1
  have dUi : ∀ i j,|U⁻¹ i j| ≤ L*Real.exp (-t*slabDistance i j) := fun i j => (hdec n M hε hs i j).2
  have dUiT : ∀ i j,|(U⁻¹)ᵀ i j| ≤ L*Real.exp (-t*slabDistance i j) := fun i j => by
    rw [transpose_apply,show slabDistance i j=slabDistance j i by unfold slabDistance; rw [slab_steps_symm]]
    exact dUi j i
  have oCh : offNorm (chartM U⁻¹ : Matrix (SlabCoord (Site n M)) _ ℝ) ≤ Cc := chart_off U⁻¹ ht dUi
  have oChT : offNorm (chartM U⁻¹ : Matrix (SlabCoord (Site n M)) _ ℝ)ᵀ ≤ Cc := by
    rw [chartM_transpose]; exact chart_off (U⁻¹)ᵀ ht dUiT
  have oChB : offNorm (chartM U : Matrix (SlabCoord (Site n M)) _ ℝ) ≤ Cc := chart_off U ht dU
  have oD : offNorm D ≤ Cd := drift_off U ht dU
  have eF : flowMat Dᵀ τ=oneLegMat U τ := by ext b c; rfl
  have oFT : offNorm (flowMat Dᵀ τ)ᵀ ≤ Φ := by
    rw [eF]
    refine offNorm_local _ (by positivity) hμ (fun b c => ?_) (fun b c => ?_)
    · rw [transpose_apply]; exact oneLegMat_le_one hu hτ c b
    · rw [transpose_apply,coordDist_comm]; exact hflow n M hε hs hτ c b
  have hΦ1 : 1 ≤ Φ := phiF_ge_one hκ hμ hτ
  have hΦ : 0 ≤ Φ := zero_le_one.trans hΦ1
  set Ch : Matrix (SlabCoord (Site n M)) _ ℝ := chartM U⁻¹
  set F := flowMat Dᵀ τ
  set G : Matrix (SlabCoord (Site n M)) _ ℝ := Ch*Fᵀ*chartM U
  set a : Site n M → SlabCoord (Site n M) → ℝ := fun i => energyPositionRow U⁻¹ i
  have ea : ∀ i,a i=chartEntry U⁻¹ (.inl i) := fun i => funext fun c => (chart_row _ i c).symm
  have hinv : chartM U*Ch=1 := by simp only [Ch]; rw [chart_mul,hUinv,chart_one]
  have hexp : ∀ l,F *ᵥ a l=∑ q,G (.inl l) q • chartEntry U⁻¹ q := by
    intro l
    rw [ea l]
    funext y
    have e : (G*Ch) (.inl l) y=(Ch*Fᵀ) (.inl l) y := by
      simp only [G]; rw [Matrix.mul_assoc,hinv,Matrix.mul_one]
    rw [Matrix.mul_apply] at e
    simp only [Ch,chartM,Matrix.of_apply] at e
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,e,Matrix.mul_apply,Matrix.transpose_apply,
      Matrix.mulVec,dotProduct,Ch,chartM,Matrix.of_apply]
    exact sum_congr rfl fun x _ => mul_comm _ _
  -- the slots
  set sJ := riseSlots σ
  have hsJ : Injective sJ := riseSlots_inj σ
  obtain ⟨k2,k3,hk3⟩ := fin3_other k1
  set s1 := sJ k1
  set s2 := sJ k2
  set s3 := sJ k3
  set so := riseRest σ 0
  have n12 : s1 ≠ s2 := hsJ.ne hk3.1
  have n13 : s1 ≠ s3 := hsJ.ne hk3.2.1
  have n23 : s2 ≠ s3 := hsJ.ne hk3.2.2
  have no1 : so ≠ s1 := rest_ne_slots σ 0 k1
  have no2 : so ≠ s2 := rest_ne_slots σ 0 k2
  have no3 : so ≠ s3 := rest_ne_slots σ 0 k3
  set sJ' : Fin 3 → Fin (1+3) := ![s1,so,s2]
  have hsJ' : Injective sJ' := vec3_inj no1.symm n12 no2
  set c : Site n M → SlabCoord (Site n M) → ℝ := fun l b => Y (slotCons (.inr l) fun _ => b)
  set v : Site n M → SlabCoord (Site n M) → ℝ := fun l => F *ᵥ a l
  set g : Site n M → SlabCoord (Site n M) → ℝ := fun l => F *ᵥ c l
  set z : Site n M → Ten (SlabCoord (Site n M)) (1+3) := fun l => legOp (colMat dd (v l)) s3 (eD dd)
  -- the propagated insertion, with the old slot in the read triple
  have hW : NormedSpace.exp (τ • cSum (j:=1+3) Dᵀ) (insJ sJ dd (fun _ l => a l) (riseTen Y σ dd))=
      insJ sJ' dd ![v,g,v] z := by
    rw [exp_insJ sJ hsJ,outJ1 σ,sum_singleton,exp_legOp]
    have e1 : (fun l => legOp (flowMat Dᵀ τ) so (riseTen Y σ dd l))=fun l => legOp (colMat dd (g l)) so (eD dd) := by
      funext l; rw [riseTen1,legOp_colMat_comp]
    rw [e1]
    set π := perm3 k1 k2 k3 hk3
    have hπ : sJ ∘ π=![s1,s2,s3] := by funext k; fin_cases k <;> rfl
    rw [← insJ_perm sJ hsJ π,hπ]
    exact insJ_swap n12 n13 n23 no1 no2 no3 dd v g (eD dd)
  rw [hW]
  -- the read pair on an insertion with the old slot in the triple
  set zz : Site n M → (Rest sJ' → SlabCoord (Site n M)) → ℝ := fun l ρ =>
    (z l).ofLp ((splitE sJ' hsJ').symm (fun _ => dd,ρ))
  have hzz : ∀ l,∑ ρ,zz l ρ^2 ≤ P := by
    intro l
    have h1 : ∑ ρ,zz l ρ^2 ≤ ‖z l‖^2 := by
      rw [norm_sq_splitE sJ' hsJ' (z l)]
      refine sum_le_sum fun ρ _ => ?_
      exact single_le_sum (f:=fun y : Fin 3 → SlabCoord (Site n M) => (z l).ofLp ((splitE sJ' hsJ').symm (y,ρ))^2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ _)
    refine h1.trans (le_of_eq_of_le (norm_colMat_eD dd (v l) s3) ?_)
    exact newCol_length hν hε hs hτ l
  have hcY : ∑ l,c l ⬝ᵥ c l ≤ ‖(WithLp.toLp 2 Y : Ten (SlabCoord (Site n M)) (1+1))‖^2 := riseTen1_norm Y σ dd
  have hAT := transpose_dissipative _ _ (slab_drift_dissipative (n:=n) (M:=M) hν hε hs)
  have hg : ∀ l,g l ⬝ᵥ g l ≤ c l ⬝ᵥ c l := fun l => by
    simp only [g,F]; rw [flowMat_mulVec]
    exact mflow_contract _ _ hAT slab_gamma_nonneg hτ _
  have key : ∀ (e0 e1 : Site n M → SlabCoord (Site n M) → ℝ) (Wm : Matrix (SlabCoord (Site n M)) _ ℝ),
      (∀ i l,a i ⬝ᵥ e0 l=Wm (.inl l) (.inl i)) → (∀ l,∑ i,(a i ⬝ᵥ e1 l)^2 ≤ P*(c l ⬝ᵥ c l)) →
      |⟪h, pairD a (sJ' 0) (sJ' 1) (insJ sJ' dd ![e0,e1,v] z)⟫_ℝ| ≤
        offNorm Wm*offNorm G*(P*‖(WithLp.toLp 2 Y : Ten (SlabCoord (Site n M)) (1+1))‖)*dRead U h := by
    intro e0 e1 Wm hWm hB
    rw [pair_new_read sJ' hsJ' a dd ![e0,e1,v] z h]
    simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]
    set ζ : Site n M → Site n M → (Rest sJ' → SlabCoord (Site n M)) → ℝ := fun l i ρ => (a i ⬝ᵥ e1 l)*zz l ρ
    have e3 : ∀ l i ρ,read3 sJ' hsJ' (fun k (_ : Unit) => ![a i,a i,v l] k) h ((),ρ)=
        ∑ q,G (.inl l) q*read3 sJ' hsJ' (fun k (_ : Unit) => ![chartEntry U⁻¹ (.inl i),chartEntry U⁻¹ (.inl i),
          chartEntry U⁻¹ q] k) h ((),ρ) := by
      intro l i ρ
      rw [show v l=∑ q,G (.inl l) q • chartEntry U⁻¹ q from hexp l,read3_col2_sum,ea i]
    have heq : (∑ l,∑ i,((a i ⬝ᵥ e0 l)*(a i ⬝ᵥ e1 l))*∑ ρ,(z l).ofLp ((splitE sJ' hsJ').symm (fun _ => dd,ρ))*
        read3 sJ' hsJ' (fun k (_ : Unit) => ![a i,a i,v l] k) h ((),ρ))=
        ∑ l,∑ i,∑ q,Wm (.inl l) (.inl i)*G (.inl l) q*∑ ρ,ζ l i ρ*
          read3 sJ' hsJ' (fun k (_ : Unit) => ![chartEntry U⁻¹ (.inl i),chartEntry U⁻¹ (.inl i),chartEntry U⁻¹ q] k) h ((),ρ) := by
      refine sum_congr rfl fun l _ => sum_congr rfl fun i _ => ?_
      rw [hWm i l]
      simp only [e3,mul_sum,ζ,zz]
      rw [sum_comm]
      exact sum_congr rfl fun q _ => sum_congr rfl fun ρ _ => by ring
    rw [heq]
    refine (off_pair_all2 U sJ' hsJ' h Wm G ζ).trans ?_
    have hd : 0 ≤ dRead U h := dRead_nonneg U h
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_
      (mul_nonneg (offNorm_nonneg _) (offNorm_nonneg _))) hd
    have hs1 : ∑ l,∑ i,∑ ρ,ζ l i ρ^2 ≤ (P*‖(WithLp.toLp 2 Y : Ten (SlabCoord (Site n M)) (1+1))‖)^2 := by
      have e : ∀ l,∑ i,∑ ρ,ζ l i ρ^2=(∑ i,(a i ⬝ᵥ e1 l)^2)*∑ ρ,zz l ρ^2 := fun l => by
        simp only [ζ,mul_pow,← mul_sum,sum_mul]
      simp only [e]
      calc ∑ l,(∑ i,(a i ⬝ᵥ e1 l)^2)*∑ ρ,zz l ρ^2 ≤ ∑ l,(P*(c l ⬝ᵥ c l))*P :=
            sum_le_sum fun l _ => mul_le_mul (hB l) (hzz l) (sum_nonneg fun _ _ => sq_nonneg _)
              (mul_nonneg hP (by simp only [dotProduct]; exact sum_nonneg fun _ _ => mul_self_nonneg _))
        _ = P^2*∑ l,c l ⬝ᵥ c l := by rw [mul_sum]; exact sum_congr rfl fun l _ => by ring
        _ ≤ P^2*‖(WithLp.toLp 2 Y : Ten (SlabCoord (Site n M)) (1+1))‖^2 :=
            mul_le_mul_of_nonneg_left hcY (sq_nonneg _)
        _ = _ := by ring
    calc Real.sqrt (∑ l,∑ i,∑ ρ,ζ l i ρ^2) ≤ Real.sqrt ((P*‖(WithLp.toLp 2 Y : Ten (SlabCoord (Site n M)) (1+1))‖)^2) :=
          Real.sqrt_le_sqrt hs1
      _ = _ := Real.sqrt_sq (by positivity)
  -- the offset norms
  have pG : offNorm G ≤ Cc*Φ*Cc := by
    refine (offNorm_mul _ _).trans (mul_le_mul ?_ oChB (offNorm_nonneg _) (by positivity))
    exact (offNorm_mul _ _).trans (mul_le_mul oCh oFT (offNorm_nonneg _) hCc)
  have fin : ∀ Wm : Matrix (SlabCoord (Site n M)) _ ℝ,offNorm Wm ≤ Cc*(Φ*max Cd 1)*Cc →
      offNorm Wm*offNorm G*(P*‖(WithLp.toLp 2 Y : Ten (SlabCoord (Site n M)) (1+1))‖)*dRead U h ≤
        Cc^4*max Cd 1*P*Φ^3*‖(WithLp.toLp 2 Y : Ten (SlabCoord (Site n M)) (1+1))‖*dRead U h := by
    intro Wm hWm
    have hd : 0 ≤ dRead U h := dRead_nonneg U h
    have hY0 := norm_nonneg (WithLp.toLp 2 Y : Ten (SlabCoord (Site n M)) (1+1))
    have hm1 : 0 ≤ max Cd 1 := le_max_of_le_right zero_le_one
    have h1 := mul_le_mul hWm pG (offNorm_nonneg _) (by positivity)
    have h2 : Φ^2 ≤ Φ^3 := pow_le_pow_right₀ hΦ1 (by norm_num)
    calc offNorm Wm*offNorm G*(P*‖(WithLp.toLp 2 Y : Ten (SlabCoord (Site n M)) (1+1))‖)*dRead U h
        ≤ Cc*(Φ*max Cd 1)*Cc*(Cc*Φ*Cc)*(P*‖(WithLp.toLp 2 Y : Ten (SlabCoord (Site n M)) (1+1))‖)*dRead U h := by
          gcongr
      _ = Cc^4*max Cd 1*P*Φ^2*‖(WithLp.toLp 2 Y : Ten (SlabCoord (Site n M)) (1+1))‖*dRead U h := by ring
      _ ≤ _ := by gcongr
  have hdot1 : ∀ i l,a i ⬝ᵥ v l=(Ch*Fᵀ*Chᵀ) (.inl l) (.inl i) := by
    intro i l
    simp only [v]; rw [ea i,ea l]
    simp only [Ch,Matrix.mul_apply,Matrix.transpose_apply,dotProduct,Matrix.mulVec,mul_sum,sum_mul]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by simp only [chartM,Matrix.of_apply]; ring
  have hdot0 : ∀ i l,a i ⬝ᵥ (Dᵀ *ᵥ v l)=(Ch*(Dᵀ*F)ᵀ*Chᵀ) (.inl l) (.inl i) := by
    intro i l
    simp only [v]; rw [ea i,ea l]
    simp only [Ch,Matrix.mul_apply,Matrix.transpose_apply,dotProduct,Matrix.mulVec,mul_sum,sum_mul]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun a' _ => sum_congr rfl fun b _ => by simp only [chartM,Matrix.of_apply]; ring
  have p0 : offNorm (Ch*(Dᵀ*F)ᵀ*Chᵀ) ≤ Cc*(Φ*max Cd 1)*Cc := by
    rw [transpose_mul,transpose_transpose]
    refine (offNorm_mul _ _).trans (mul_le_mul ?_ oChT (offNorm_nonneg _) (by positivity))
    refine (offNorm_mul _ _).trans (mul_le_mul oCh ?_ (offNorm_nonneg _) hCc)
    exact (offNorm_mul _ _).trans (mul_le_mul oFT (oD.trans (le_max_left _ _)) (offNorm_nonneg _) hΦ)
  have p1 : offNorm (Ch*Fᵀ*Chᵀ) ≤ Cc*(Φ*max Cd 1)*Cc := by
    refine (offNorm_mul _ _).trans (mul_le_mul ?_ oChT (offNorm_nonneg _) (by positivity))
    refine (offNorm_mul _ _).trans (mul_le_mul oCh ?_ (offNorm_nonneg _) hCc)
    exact oFT.trans (le_mul_of_one_le_right hΦ (le_max_right _ _))
  -- the two positions of the drift
  have hpair : pairD a (riseSlots σ k1) (riseRest σ 0)=pairD a (sJ' 0) (sJ' 1) := rfl
  rw [hpair]
  fin_cases q
  · -- the drift on the read new leg
    have hq : oneOld σ k1 0 0=sJ' 0 := rfl
    simp only [Fin.zero_eta,Fin.isValue]
    rw [hq,legOp_insJ_slot sJ' hsJ']
    have ec : (fun k' l => if k'=0 then Dᵀ *ᵥ (![v,g,v] : Fin 3 → _ → _ → ℝ) k' l else (![v,g,v] : Fin 3 → _ → _ → ℝ) k' l)=
        ![fun l => Dᵀ *ᵥ v l,g,v] := by
      funext k' l; fin_cases k' <;> rfl
    rw [ec]
    refine (key _ g _ hdot0 (fun l => ?_)).trans (fin _ p0)
    refine le_of_eq_of_le (sum_congr rfl fun i _ => by rw [dotProduct_comm]) ?_
    exact (epr_bessel hν hε hs (g l)).trans (mul_le_mul_of_nonneg_left (hg l) hP)
  · -- the drift on the old leg: `a_i·C^Tg=(Ca_i)·g=-b_i·g`
    have hq : oneOld σ k1 0 1=sJ' 1 := rfl
    simp only [Fin.mk_one,Fin.isValue]
    rw [hq,legOp_insJ_slot sJ' hsJ']
    have ec : (fun k' l => if k'=1 then Dᵀ *ᵥ (![v,g,v] : Fin 3 → _ → _ → ℝ) k' l else (![v,g,v] : Fin 3 → _ → _ → ℝ) k' l)=
        ![v,fun l => Dᵀ *ᵥ g l,v] := by
      funext k' l; fin_cases k' <;> rfl
    rw [ec]
    refine (key v _ _ hdot1 (fun l => ?_)).trans (fin _ p1)
    have hm : ∀ i,a i ⬝ᵥ (Dᵀ *ᵥ g l)=-(g l ⬝ᵥ siteReadingRow U⁻¹ true i) := by
      intro i
      rw [dotProduct_mulVec,vecMul_transpose]
      have : D *ᵥ a i=-siteReadingRow U⁻¹ true i := by
        rw [show a i=siteReadingRow U⁻¹ false i from (position_site_row _ i).symm]
        exact drift_position_sign hν zero_le_one hε hs i
      rw [this,neg_dotProduct,dotProduct_comm]
    refine le_of_eq_of_le (sum_congr rfl fun i _ => by rw [hm i,neg_sq]) ?_
    exact (site_row_bessel hν hε hs true (g l)).trans (mul_le_mul_of_nonneg_left (hg l) hP)

end old1
section chain1
variable {ν : ℝ}

theorem phiF_le_max {κ κ' μ μ' τ : ℝ} (hκ : 0 ≤ κ) (hμ : 0<μ) (hμ' : 0<μ') (hτ : 0 ≤ τ) :
    phiF κ μ τ ≤ phiF (max κ κ') (min μ μ') τ := by
  unfold phiF
  have hm : 0 < min μ μ' := lt_min hμ hμ'
  have h1 : 2*(τ*κ)/μ ≤ 2*(τ*max κ κ')/min μ μ' :=
    div_le_div₀ (by have : (0:ℝ) ≤ max κ κ' := le_max_of_le_left hκ; positivity)
      (by have := mul_le_mul_of_nonneg_left (le_max_left κ κ') hτ; linarith) hm (min_le_left _ _)
  have h2 : 2/μ ≤ 2/min μ μ' := div_le_div_of_nonneg_left (by norm_num) hm (min_le_left _ _)
  have a1 : 0 ≤ 2*(2*(τ*κ)/μ+2) := by positivity
  have b1 : 2*(2*(τ*κ)/μ+2) ≤ 2*(2*(τ*max κ κ')/min μ μ'+2) := by linarith
  have a2 : 0 ≤ 2*(1+2/μ) := by positivity
  have b2 : 2*(1+2/μ) ≤ 2*(1+2/min μ μ') := by linarith
  have c1 := pow_le_pow_left₀ a1 b1 3
  have c2 := pow_le_pow_left₀ a2 b2 3
  have := mul_le_mul_of_nonneg_left c1 (Real.exp_pos 1).le
  linarith

set_option maxHeartbeats 1000000 in
/-- **Every read pair of the rise of a two-leg tensor**: two new legs (`rise_two_new`), or the
read new leg and the old leg (`rise_one_old1`); two old legs do not occur. -/
theorem rise_any_pair1 (hν : 0<ν) :
    ∃ K κ μ : ℝ,0 ≤ K ∧ 0 ≤ κ ∧ 0<μ ∧
      ∀ (n M : ℕ) [NeZero M] {ε : ℝ} (hε : 0≤ε) (hs : 3*ε<ν^4),0<n →
      ∀ {τ : ℝ},0 ≤ τ → ∀ (σ : Equiv.Perm (Fin (1+3))) (r0 r1 : Fin (1+3)),r0 ≠ r1 →
      ∀ q : Fin (1+3),(q=r0 ∨ q=r1) →
      ∀ (dd : SlabCoord (Site n M)) (Y : SlotArray (SlabCoord (Site n M)) (1+1)) (h : Ten (SlabCoord (Site n M)) (1+3)),
      |⟪h, pairD (fun i => energyPositionRow (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹ i) r0 r1
          (legOp (energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs))ᵀ q
            (NormedSpace.exp (τ • cSum (j:=1+3) (energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs))ᵀ)
              (insJ (riseSlots σ) dd (fun _ l => energyPositionRow (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹ l)
                (riseTen Y σ dd))))⟫_ℝ| ≤
        K*phiF κ μ τ^3*‖(WithLp.toLp 2 Y : Ten (SlabCoord (Site n M)) (1+1))‖*
            dRead (hartreeEnergyRoot n M hν zero_le_one hε hs) h := by
  obtain ⟨K2,κ1,μ1,hK2,hκ1,hμ1,b2⟩ := rise_two_new hν
  obtain ⟨K1,κ2,μ2,hK1,hκ2,hμ2,b1⟩ := rise_one_old1 hν
  refine ⟨K1+K2,max κ1 κ2,min μ1 μ2,by positivity,le_max_of_le_left hκ1,lt_min hμ1 hμ2,
    fun n M _ ε hε hs hn τ hτ σ r0 r1 hr q hq dd Y h => ?_⟩
  set a : Site n M → SlabCoord (Site n M) → ℝ := fun i => energyPositionRow (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹ i
  set W := NormedSpace.exp (τ • cSum (j:=1+3) (energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs))ᵀ)
    (insJ (riseSlots σ) dd (fun _ l => a l) (riseTen Y σ dd))
  set Φ := phiF (max κ1 κ2) (min μ1 μ2) τ
  set Yn := ‖(WithLp.toLp 2 Y : Ten (SlabCoord (Site n M)) (1+1))‖
  set dh := dRead (hartreeEnergyRoot n M hν zero_le_one hε hs) h
  have hd : 0 ≤ dh := dRead_nonneg _ h
  have hY0 : 0 ≤ Yn := norm_nonneg _
  have p1 : phiF κ1 μ1 τ ≤ Φ := phiF_le_max hκ1 hμ1 hμ2 hτ
  have p2 : phiF κ2 μ2 τ ≤ Φ := by
    have := phiF_le_max (κ':=κ1) (μ':=μ1) hκ2 hμ2 hμ1 hτ
    rwa [max_comm,min_comm] at this
  have q1 := phiF_ge_one hκ1 hμ1 hτ
  have q2 := phiF_ge_one hκ2 hμ2 hτ
  have toK2 : ∀ B,B ≤ K2*phiF κ1 μ1 τ^3*Yn*dh → B ≤ (K1+K2)*Φ^3*Yn*dh := fun B hB => by
    refine hB.trans ?_
    have e := pow_le_pow_left₀ (by linarith) p1 3
    have : K2*phiF κ1 μ1 τ^3 ≤ (K1+K2)*Φ^3 :=
      mul_le_mul (by linarith) e (by positivity) (by have := q1.trans p1; positivity)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this hY0) hd
  have toK1 : ∀ B,B ≤ K1*phiF κ2 μ2 τ^3*Yn*dh → B ≤ (K1+K2)*Φ^3*Yn*dh := fun B hB => by
    refine hB.trans ?_
    have e := pow_le_pow_left₀ (by linarith) p2 3
    have : K1*phiF κ2 μ2 τ^3 ≤ (K1+K2)*Φ^3 :=
      mul_le_mul (by linarith) e (by positivity) (by have := q2.trans p2; positivity)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this hY0) hd
  have ordered : ∀ r0' r1' : Fin (1+3),r0' ≠ r1' → (r0' ∈ Set.range (riseSlots σ) ∨ r1' ∉ Set.range (riseSlots σ)) →
      ∀ q',(q'=r0' ∨ q'=r1') →
      |⟪h, pairD a r0' r1' (legOp (energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs))ᵀ q' W)⟫_ℝ| ≤
        (K1+K2)*Φ^3*Yn*dh := by
    intro r0' r1' hr' hcase q' hq'
    by_cases m0 : r0' ∈ Set.range (riseSlots σ) <;> by_cases m1 : r1' ∈ Set.range (riseSlots σ)
    · obtain ⟨k1,e0⟩ := m0; obtain ⟨k2,e1⟩ := m1
      have hk : k1 ≠ k2 := fun e => hr' (by rw [← e0,← e1,e])
      subst e0 e1
      rcases hq' with rfl | rfl
      · exact toK2 _ (b2 n M hε hs hn hτ σ k1 k2 hk dd Y h)
      · rw [pairD_swap]
        exact toK2 _ (b2 n M hε hs hn hτ σ k2 k1 hk.symm dd Y h)
    · obtain ⟨k1,e0⟩ := m0
      obtain ⟨m,e1⟩ := old_slot σ m1
      subst e0 e1
      rcases hq' with rfl | rfl
      · exact toK1 _ (b1 n M hε hs hn hτ σ k1 m 0 dd Y h)
      · exact toK1 _ (b1 n M hε hs hn hτ σ k1 m 1 dd Y h)
    · exact absurd m1 (hcase.resolve_left m0)
    · obtain ⟨m0',e0⟩ := old_slot σ m0
      obtain ⟨m1',e1⟩ := old_slot σ m1
      exact absurd (by rw [← e0,← e1,Subsingleton.elim m0' m1']) hr'
  by_cases hc : r0 ∈ Set.range (riseSlots σ) ∨ r1 ∉ Set.range (riseSlots σ)
  · exact ordered r0 r1 hr hc q hq
  · push Not at hc
    rw [pairD_swap]
    exact ordered r1 r0 hr.symm (Or.inl hc.2) q hq.symm

set_option maxHeartbeats 1000000 in
/-- **The selected drift of the propagated rise of a two-leg tensor** (`rise_selected` with
`rise_any_pair1`): no two-leg constant of the source. -/
theorem rise_selected1 (hν : 0<ν) :
    ∃ K2 κ1 μ1 : ℝ,0 ≤ K2 ∧ 0 ≤ κ1 ∧ 0<μ1 ∧
      ∀ (n M : ℕ) [NeZero M] {ε : ℝ} (hε : 0≤ε) (hs : 3*ε<ν^4),0<n →
      ∀ {τ : ℝ},0 ≤ τ → ∀ {d : ℕ},d=1 → ∀ (Y : SlotArray (SlabCoord (Site n M)) (d+1)),SlotSymmetric Y →
      ∀ h : Ten (SlabCoord (Site n M)) (d+3),
      |∑ t,h.ofLp t*(selectedDrift (hartreeEnergyRoot n M hν zero_le_one hε hs)
          (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹
          (cTen (NormedSpace.exp (τ • cSum (j:=d+3) (energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs))ᵀ)
            (riseL (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹ d (WithLp.toLp 2 Y)))) t).re| ≤
        ((d:ℝ)+1)*(2*((d+3).choose 2:ℕ))*
          (K2*phiF κ1 μ1 τ^3*‖(WithLp.toLp 2 Y : Ten (SlabCoord (Site n M)) (d+1))‖*
              dRead (hartreeEnergyRoot n M hν zero_le_one hε hs) h) := by
  obtain ⟨K2,κ1,μ1,hK2,hκ1,hμ1,hb⟩ := rise_any_pair1 hν
  refine ⟨K2,κ1,μ1,hK2,hκ1,hμ1,fun n M _ ε hε hs hn τ hτ d hd1 Y hY h => ?_⟩
  set U := hartreeEnergyRoot n M hν zero_le_one hε hs
  set D := energyDriftMatrix U
  set a : Site n M → SlabCoord (Site n M) → ℝ := fun i => energyPositionRow U⁻¹ i
  set dd : SlabCoord (Site n M) := Sum.inl (Classical.arbitrary (Site n M))
  set Bd := K2*phiF κ1 μ1 τ^3*‖(WithLp.toLp 2 Y : Ten (SlabCoord (Site n M)) (d+1))‖*dRead U h
  set Wσ := fun σ : Equiv.Perm (Fin (d+3)) => NormedSpace.exp (τ • cSum (j:=d+3) Dᵀ)
    (insJ (riseSlots σ) dd (fun _ l => a l) (riseTen Y σ dd))
  set c : ℝ := -((d:ℝ)+1)/((d+3).factorial:ℝ)
  have hK : NormedSpace.exp (τ • cSum (j:=d+3) Dᵀ) (riseL U⁻¹ d (WithLp.toLp 2 Y))=c • ∑ σ,Wσ σ := by
    have e : riseL U⁻¹ d (WithLp.toLp 2 Y)=(WithLp.toLp 2 (slotRaise U⁻¹ Y) : Ten (SlabCoord (Site n M)) (d+3)) := rfl
    rw [e,rise_split U⁻¹ hY dd,map_smul,map_sum]
  set K := NormedSpace.exp (τ • cSum (j:=d+3) Dᵀ) (riseL U⁻¹ d (WithLp.toLp 2 Y))
  have e1 : (∑ t,h.ofLp t*(selectedDrift U U⁻¹ (cTen K) t).re)=
      ⟪h, ∑ s : LegPair (d+3),pairD a (legOfPair s 0) (legOfPair s 1) (∑ q ∈ s.val,legOp Dᵀ q K)⟫_ℝ := by
    simp only [selected_ten,cTen,Complex.ofReal_re]
    rw [PiLp.inner_apply]
    exact sum_congr rfl fun t _ => by simp only [RCLike.inner_apply,conj_trivial]; ring
  rw [e1,hK]
  have e2 : ⟪h, ∑ s : LegPair (d+3),pairD a (legOfPair s 0) (legOfPair s 1)
      (∑ q ∈ s.val,legOp Dᵀ q (c • ∑ σ,Wσ σ))⟫_ℝ=
      c*∑ s : LegPair (d+3),∑ q ∈ s.val,∑ σ,⟪h, pairD a (legOfPair s 0) (legOfPair s 1) (legOp Dᵀ q (Wσ σ))⟫_ℝ := by
    simp only [map_smul,map_sum,inner_sum,inner_smul_right,smul_sum,mul_sum]
  rw [e2,abs_mul]
  have hBd : 0 ≤ Bd := by
    have hd : 0 ≤ dRead U h := Real.iSup_nonneg fun _ => by split_ifs <;> positivity
    have := phiF_ge_one hκ1 hμ1 hτ
    positivity
  have hterm : ∀ s : LegPair (d+3),∀ q ∈ s.val,∀ σ,
      |⟪h, pairD a (legOfPair s 0) (legOfPair s 1) (legOp Dᵀ q (Wσ σ))⟫_ℝ| ≤ Bd :=
    fun s q hq σ => by
      subst hd1
      exact hb n M hε hs hn hτ σ _ _ (legOfPair_ne s) q (mem_pair_val s hq) dd Y h
  have hsum : |∑ s : LegPair (d+3),∑ q ∈ s.val,∑ σ,⟪h, pairD a (legOfPair s 0) (legOfPair s 1) (legOp Dᵀ q (Wσ σ))⟫_ℝ| ≤
      ((d+3).choose 2:ℕ)*(2*(((d+3).factorial:ℕ)*Bd)) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have h1 : ∀ s : LegPair (d+3),|∑ q ∈ s.val,∑ σ,⟪h, pairD a (legOfPair s 0) (legOfPair s 1) (legOp Dᵀ q (Wσ σ))⟫_ℝ| ≤
        2*(((d+3).factorial:ℕ)*Bd) := by
      intro s
      refine (abs_sum_le_sum_abs _ _).trans ?_
      have h2 : ∀ q ∈ s.val,|∑ σ,⟪h, pairD a (legOfPair s 0) (legOfPair s 1) (legOp Dᵀ q (Wσ σ))⟫_ℝ| ≤
          ((d+3).factorial:ℕ)*Bd := by
        intro q hq
        refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun σ _ => hterm s q hq σ).trans (le_of_eq ?_))
        rw [sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]
      refine (sum_le_sum h2).trans (le_of_eq ?_)
      rw [sum_const,leg_pair_card,nsmul_eq_mul]; norm_num
    refine (sum_le_sum fun s _ => h1 s).trans (le_of_eq ?_)
    rw [sum_const,card_univ,card_legPair,nsmul_eq_mul]
  have hc : |c|=((d:ℝ)+1)/((d+3).factorial:ℝ) := by
    simp only [c,abs_div,abs_neg]
    rw [abs_of_pos (by positivity),abs_of_pos (by positivity)]
  rw [hc]
  have hf : (0:ℝ)<((d+3).factorial:ℝ) := by positivity
  refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans (le_of_eq ?_)
  field_simp

set_option maxHeartbeats 1000000 in
/-- **The window rise of the selected drift, two-leg source** (`window_selected` with
`rise_selected1`). -/
theorem window_selected1 (hν : 0<ν) :
    ∃ K2 κ1 μ1 : ℝ,0 ≤ K2 ∧ 0 ≤ κ1 ∧ 0<μ1 ∧
      ∀ (n M : ℕ) [NeZero M] {ε : ℝ} (hε : 0≤ε) (hs : 3*ε<ν^4),0<n →
      ∀ {d : ℕ},d=1 → ∀ (Y : ℝ → Ten (SlabCoord (Site n M)) (d+1)),Continuous Y → (∀ u,SlotSymmetric (Y u).ofLp) →
      ∀ {r T' X s : ℝ},0 ≤ T' → 0 ≤ s → 0 ≤ X →
      (∀ u ∈ Set.Ioc (r-T') r,‖Y u‖ ≤ X) →
      ∀ h : Ten (SlabCoord (Site n M)) (d+3),
      |(n:ℝ)*ε*∑ t,h.ofLp t*(selectedDrift (hartreeEnergyRoot n M hν zero_le_one hε hs)
          (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹
          (cTen (∫ u in (r-T')..r,NormedSpace.exp ((r-u) • ((n:ℝ) •
              cSum (j:=d+3) (energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs))ᵀ-s • 1))
            (((n:ℝ)*ε) • riseL (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹ d (Y u)))) t).re| ≤
        |(n:ℝ)*ε^2| *(T'*n)*(((d:ℝ)+1)*(2*((d+3).choose 2:ℕ))*
          (K2*phiF κ1 μ1 (n*T')^3*X*dRead (hartreeEnergyRoot n M hν zero_le_one hε hs) h)) := by
  obtain ⟨K2,κ1,μ1,hK2,hκ1,hμ1,hb⟩ := rise_selected1 hν
  refine ⟨K2,κ1,μ1,hK2,hκ1,hμ1,fun n M _ ε hε hs hn d hd1 Y cY hY r T' X s hT' hs0 hX0 hX h => ?_⟩
  set U := hartreeEnergyRoot n M hν zero_le_one hε hs
  set Xc : Ten (SlabCoord (Site n M)) (d+3) →L[ℝ] Ten (SlabCoord (Site n M)) (d+3) := cSum (energyDriftMatrix U)ᵀ
  set R := riseL U⁻¹ d
  set L := (innerSL ℝ h).comp (selR U U⁻¹ : Ten (SlabCoord (Site n M)) (d+3) →L[ℝ] _)
  have hn' : (0:ℝ)<n := Nat.cast_pos.2 hn
  set B := ((d:ℝ)+1)*(2*((d+3).choose 2:ℕ))*
    (K2*phiF κ1 μ1 (n*T')^3*X*dRead U h)
  have cf : Continuous fun u => ((n:ℝ)*ε) • R (Y u) := (R.continuous.comp cY).const_smul _
  have ce : Continuous fun u : ℝ => NormedSpace.exp ((r-u) • ((n:ℝ) • Xc-s • 1)) :=
    (exp_cont _).comp (continuous_const.sub continuous_id)
  rw [sel_re]
  have e1 : ⟪h, selR U U⁻¹ (∫ u in (r-T')..r,NormedSpace.exp ((r-u) • ((n:ℝ) • Xc-s • 1)) (((n:ℝ)*ε) • R (Y u)))⟫_ℝ=
      ∫ u in (r-T')..r,L (NormedSpace.exp ((r-u) • ((n:ℝ) • Xc-s • 1)) (((n:ℝ)*ε) • R (Y u))) := by
    exact (ContinuousLinearMap.intervalIntegral_comp_comm L ((ce.clm_apply cf).intervalIntegrable _ _)).symm
  rw [e1]
  have hpt : ∀ u ∈ Set.uIoc (r-T') r,‖L (NormedSpace.exp ((r-u) • ((n:ℝ) • Xc-s • 1)) (((n:ℝ)*ε) • R (Y u)))‖ ≤
      |(n:ℝ)*ε| *B := by
    intro u hu
    rw [Set.uIoc_of_le (by linarith)] at hu
    have hτ : 0 ≤ (r-u)*n := mul_nonneg (by linarith [hu.2]) hn'.le
    have hτT : (r-u)*n ≤ n*T' := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left (by linarith [hu.1]) hn'.le
    have hb1 := hb n M hε hs hn hτ hd1 (Y u) (hY u) h
    rw [sel_re] at hb1
    rw [exp_level_split,ContinuousLinearMap.smul_apply,map_smul,map_smul,map_smul,Real.norm_eq_abs,
      smul_eq_mul,smul_eq_mul,abs_mul,abs_mul,abs_of_pos (Real.exp_pos _)]
    have hex : Real.exp (-(s*(r-u))) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [hu.2])
    have hB : |⟪h, selR U U⁻¹ (NormedSpace.exp (((r-u)*n) • Xc) (R (WithLp.toLp 2 (Y u).ofLp)))⟫_ℝ| ≤ B := by
      refine hb1.trans ?_
      have hd : 0 ≤ dRead U h := Real.iSup_nonneg fun _ => by split_ifs <;> positivity
      have p1 := phiF_mono hκ1 hμ1 hτ hτT
      have q1 := phiF_ge_one hκ1 hμ1 hτ
      have hYX : ‖(WithLp.toLp 2 (Y u).ofLp : Ten (SlabCoord (Site n M)) (d+1))‖ ≤ X := hX u hu
      have hbrk := brk_nonneg n (le_refl (0:ℝ))
      have hP := physRowConst_nonneg ν
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by linarith) p1 3) hK2) hYX (norm_nonneg _) (mul_nonneg hK2 (pow_nonneg (by linarith) 3))) hd
    have hB0 : 0 ≤ B := (abs_nonneg _).trans hB
    simp only [L,ContinuousLinearMap.comp_apply,innerSL_apply_apply] at hB ⊢
    calc Real.exp (-(s*(r-u)))*(|(n:ℝ)*ε| *|⟪h, selR U U⁻¹ (NormedSpace.exp (((r-u)*n) • Xc) (R (Y u)))⟫_ℝ|)
        ≤ 1*(|(n:ℝ)*ε| *B) := mul_le_mul hex (mul_le_mul_of_nonneg_left hB (abs_nonneg _)) (by positivity) zero_le_one
      _ = |(n:ℝ)*ε| *B := one_mul _
  have hI := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  rw [Real.norm_eq_abs] at hI
  rw [abs_mul]
  have hB0 : 0 ≤ B := by
    have hd : 0 ≤ dRead U h := Real.iSup_nonneg fun _ => by split_ifs <;> positivity
    have hnT : 0 ≤ (n:ℝ)*T' := by positivity
    have := phiF_ge_one hκ1 hμ1 hnT
    positivity
  have hw : |r-(r-T')|=T' := by rw [sub_sub_cancel,abs_of_nonneg hT']
  rw [hw] at hI
  have h2 : |(n:ℝ)*ε| *(|(n:ℝ)*ε| *B*T')=|(n:ℝ)*ε^2| *(T'*n)*B := by
    rw [← mul_assoc,← mul_assoc,← abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ n*ε^2),
      abs_of_nonneg (by positivity : (0:ℝ) ≤ n*ε*(n*ε))]
    ring
  rw [← h2]
  exact mul_le_mul_of_nonneg_left hI (abs_nonneg _)

set_option maxHeartbeats 1000000 in
/-- **The selected drift of the first level** (`sel_level` with `window_selected1`). -/
theorem sel_level1 (hν : 0<ν) :
    ∃ K2 κ1 μ1 : ℝ,0 ≤ K2 ∧ 0 ≤ κ1 ∧ 0<μ1 ∧
      ∀ (n M : ℕ) [NeZero M] {ε : ℝ} (hε : 0≤ε) (hs : 3*ε<ν^4),0<n →
      ∀ {d : ℕ},d=1 → ∀ (Y g : ℝ → Ten (SlabCoord (Site n M)) (d+3)) {Yp : ℝ → Ten (SlabCoord (Site n M)) (d+1)},
      Continuous Yp → (∀ u,SlotSymmetric (Yp u).ofLp) → Continuous g →
      (∀ u,Y u=((n:ℝ)*ε) • riseL (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹ d (Yp u)+g u) →
      ∀ {s0 r T Th A X : ℝ},0 ≤ s0 → 0 ≤ T → (n:ℝ)*T ≤ Th → 0 ≤ X →
      TwoRd hν hε hs (duh (levGen hν hε hs (d+3) n s0) Y (r-T)) Th A →
      (∀ u ∈ Set.Ioc (r-T) r,‖Yp u‖ ≤ X) →
      ∀ h : Ten (SlabCoord (Site n M)) (d+3),
      |(n:ℝ)*ε*⟪h, selR (hartreeEnergyRoot n M hν zero_le_one hε hs) (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹
          (duh (levGen hν hε hs (d+3) n s0) Y r)⟫_ℝ| ≤
        |(n:ℝ)*ε| *((2*((d+2+1).choose 2:ℕ))*(physRowConst ν*‖h‖*(A*brk n (n*T)+physRowConst ν*∫ u in (r-T)..r,‖g u‖)))+
        |(n:ℝ)*ε^2| *(T*n)*(((d:ℝ)+1)*(2*((d+3).choose 2:ℕ))*
          (K2*phiF κ1 μ1 (n*T)^3*X*dRead (hartreeEnergyRoot n M hν zero_le_one hε hs) h)) := by
  obtain ⟨K2,κ1,μ1,hK2,hκ1,hμ1,hw⟩ := window_selected1 hν
  refine ⟨K2,κ1,μ1,hK2,hκ1,hμ1,fun n M _ ε hε hs hn d hd1 Y g Yp cYp sYp cg eY s0 r T Th A X hs0 hT hTh hX0 htw hX h => ?_⟩
  set U := hartreeEnergyRoot n M hν zero_le_one hε hs
  set f : ℝ → Ten (SlabCoord (Site n M)) (d+3) := fun u => ((n:ℝ)*ε) • riseL U⁻¹ d (Yp u)
  have cf : Continuous f := ((riseL U⁻¹ d).continuous.comp cYp).const_smul _
  have eY' : Y=fun u => f u+g u := funext eY
  rw [eY'] at htw ⊢
  have h1 := sel_far_ins hν hε hs hn (j:=d+2) hs0 cf cg hT hTh htw h
  have h2 := hw n M hε hs hn hd1 Yp cYp sYp hT hs0 hX0 hX h
  rw [sel_re] at h2
  set W := ∫ u in (r-T)..r,NormedSpace.exp ((r-u) • levGen hν hε hs (d+3) n s0) (f u)
  have eW : W=∫ u in (r-T)..r,NormedSpace.exp ((r-u) • ((n:ℝ) •
      cSum (j:=d+3) (energyDriftMatrix U)ᵀ-s0 • 1)) (((n:ℝ)*ε) • riseL U⁻¹ d (Yp u)) := rfl
  rw [← eW] at h2
  set P1 := ⟪h, selR U U⁻¹ (duh (levGen hν hε hs (d+3) n s0) (fun u => f u+g u) r)⟫_ℝ
  set P2 := ⟪h, selR U U⁻¹ W⟫_ℝ
  have : (n:ℝ)*ε*P1=(n:ℝ)*ε*(P1-P2)+(n:ℝ)*ε*P2 := by ring
  rw [this]
  refine (abs_add_le _ _).trans (add_le_add ?_ h2)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)

end chain1
section slab0
variable {ν : ℝ}

theorem sel0_fin {a b F F' W W' t t' E c1 c2 d1 d2 : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hF0 : 0 ≤ F) (hF : F ≤ F')
    (hW0 : 0 ≤ W) (hW : W ≤ W') (ht0 : 0 ≤ t) (ht : t ≤ t') (hE : 0 ≤ E) (hc1 : 0 ≤ c1) (hc : c1 ≤ c2)
    (hd1 : 0 ≤ d1) (hd : d1 ≤ d2) :
    a*(c1*F)+b*t*(d1*W) ≤ a*(c2*F')+b*t'*(d2*(W'+E)) := by
  have h1 : c1*F ≤ c2*F' := mul_le_mul hc hF hF0 (hc1.trans hc)
  have h2 : d1*W ≤ d2*(W'+E) := mul_le_mul hd (by linarith) hW0 (hd1.trans hd)
  have h3 : b*t ≤ b*t' := mul_le_mul_of_nonneg_left ht hb
  exact add_le_add (mul_le_mul_of_nonneg_left h1 ha)
    (mul_le_mul h3 h2 (by positivity) (mul_nonneg hb (ht0.trans ht)))

set_option maxHeartbeats 4000000 in
/-- **The selected drift of the first test level at the cut `U_*`** (`sel_level1` on the Duhamel
form of `Z_0`, `slab_sum_first`): the bound `selB` at `i=0` with no one-old constant. -/
theorem sel_slab0 (hν : 0<ν) :
    ∃ K2 κ1 μ1 : ℝ,0 ≤ K2 ∧ 0 ≤ κ1 ∧ 0<μ1 ∧
      ∀ (n M : ℕ) [NeZero M] {ε : ℝ} (hε : 0≤ε) (hs : 3*ε<ν^4),0<n →
      ∀ (b0 H : ℝ) (sc : ℕ → ℝ) {ι : Type*} [Fintype ι] (a τ : ι → ℝ) (z : ι → ℤ × ℤ)
        {χ : ℝ → ℝ} (hχ : Continuous χ) (G : Ten (SlabCoord (Site n M)) 2) (hG : SlotSymmetric G.ofLp) (P : ℕ)
      {B p A X Y r : ℝ},0 ≤ sc 0 → 0 ≤ p → 0 ≤ A → 0 ≤ X → r ∈ Icc 0 B →
      (∀ v,‖grP (hartreeEnergyRoot n M hν zero_le_one hε hs) H a τ z 4 v‖ ≤ p*‖v‖) →
      (∀ u ∈ Icc 0 B,TwoRd hν hε hs (slabSum hν hε hs b0 H sc a τ z χ
        ((((n:ℝ)*ε) • riseL (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹ 1) G) P 0 u) (Ustar n) A) →
      (∀ u ∈ Icc 0 B,‖slabSum hν hε hs b0 H sc a τ z χ
        ((((n:ℝ)*ε) • riseL (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹ 1) G) P 0 u‖ ≤ X) →
      (∀ u,|χ u| *‖G‖ ≤ X) →
      (∀ u ∈ Icc 0 B,‖recSlab (hartreeEnergyRoot n M hν zero_le_one hε hs)
        (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹ ε b0 H sc a τ z χ
          ((((n:ℝ)*ε) • riseL (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹ 1) G) 0 P u‖ ≤ Y) →
      ∀ h : Ten (SlabCoord (Site n M)) (1+3),
      |(n:ℝ)*ε*⟪h, selR (hartreeEnergyRoot n M hν zero_le_one hε hs) (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹
          (slabSum hν hε hs b0 H sc a τ z χ
            ((((n:ℝ)*ε) • riseL (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹ 1) G) P 0 r)⟫_ℝ| ≤
        selB ν n 0 0 K2 κ1 μ1 0 1 ε b0 p A X Y ‖h‖ (dRead (hartreeEnergyRoot n M hν zero_le_one hε hs) h) := by
  obtain ⟨K2,κ1,μ1,hK2,hκ1,hμ1,hl⟩ := sel_level1 hν
  refine ⟨K2,κ1,μ1,hK2,hκ1,hμ1,
    fun n M _ ε hε hs hn b0 H sc ι _ a τ z χ hχ G hG P B p A X Y r hsc hp hA hX hrB hP hTw hXb hχX hY h => ?_⟩
  set U := hartreeEnergyRoot n M hν zero_le_one hε hs
  set S0 : Ten (SlabCoord (Site n M)) 4 := (((n:ℝ)*ε) • riseL U⁻¹ 1) G with hS0
  set Zs := slabSum hν hε hs b0 H sc a τ z χ S0 P 0
  have cZ : Continuous Zs := continuous_finset_sum _ fun l _ => rec_slab_cont U U⁻¹ ε b0 H sc a τ z S0 hχ 0 l
  have cR : Continuous (recSlab U U⁻¹ ε b0 H sc a τ z χ S0 0 P) := rec_slab_cont U U⁻¹ ε b0 H sc a τ z S0 hχ 0 P
  set g : ℝ → Ten (SlabCoord (Site n M)) (1+3) := fun u => b0 • grP U H a τ z 4 (Zs u-recSlab U U⁻¹ ε b0 H sc a τ z χ S0 0 P u)
  have cg : Continuous g := ((grP U H a τ z 4).continuous.comp (cZ.sub cR)).const_smul b0
  set Yp : ℝ → Ten (SlabCoord (Site n M)) (1+1) := fun u => χ u • G
  have cYp : Continuous Yp := hχ.smul continuous_const
  have sYp : ∀ u,SlotSymmetric (Yp u).ofLp := fun u p t => by
    simp only [Yp,PiLp.smul_apply,smul_eq_mul]; rw [hG p t]
  set Yf : ℝ → Ten (SlabCoord (Site n M)) (1+3) := fun u => ((n:ℝ)*ε) • riseL U⁻¹ 1 (Yp u)+g u
  have cYf : Continuous Yf := (((riseL U⁻¹ 1).continuous.comp cYp).const_smul _).add cg
  have eZ : ∀ r',Zs r'=duh (levGen hν hε hs (1+3) n (sc 0)) Yf r' := fun r' => by
    refine duh_unique _ cYf (fun r => ?_) (slabSum_zero hν hε hs b0 H sc a τ z χ S0 P 0) r'
    have d := slab_sum_first hν hε hs b0 H sc a τ z S0 hχ P r
    convert d using 1
    simp only [levGen,Yf,Yp,g,S0,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.one_apply,map_smul]
    rw [smul_comm (χ r) ((n:ℝ)*ε)]
    abel
  have hXp : ∀ u,‖Yp u‖ ≤ X := fun u => by
    simp only [Yp]; rw [norm_smul,Real.norm_eq_abs]; exact hχX u
  have hnr : (0:ℝ) < n := by exact_mod_cast hn
  have hU0 := Ustar_nonneg n
  have hPc := physRowConst_nonneg ν
  have hY0 : 0 ≤ Y := (norm_nonneg _).trans (hY r hrB)
  have hK0 : 0 ≤ |b0| *(p*(X+Y)) := by positivity
  have hint : ∀ T,0 ≤ T → T ≤ r → ∫ u in (r-T)..r,‖g u‖ ≤ T*(|b0| *(p*(X+Y))) := by
    intro T hT hTr
    have hle : ∀ u ∈ Set.uIoc (r-T) r,‖‖g u‖‖ ≤ |b0| *(p*(X+Y)) := by
      intro u hu
      rw [uIoc_of_le (by linarith)] at hu
      have huB : u ∈ Icc 0 B := ⟨by linarith [hu.1],hu.2.trans hrB.2⟩
      rw [norm_norm,norm_smul,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left ((hP _).trans (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
        (add_le_add (hXb u huB) (hY u huB))) hp)) (abs_nonneg _)
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hle
    rw [sub_sub_cancel,abs_of_nonneg hT] at h1
    rw [mul_comm T]
    exact (le_abs_self _).trans ((Real.norm_eq_abs _).symm ▸ h1)
  have hd0 := dRead_nonneg U h
  have hb0' : 0 ≤ brk n 0 := brk_nonneg n le_rfl
  have hbU : 0 ≤ brk n (Ustar n) := brk_nonneg n hU0
  have hc : 2*(((1+2+1).choose 2:ℕ):ℝ) ≤ 2*(((2*0+3+2+1).choose 2:ℕ):ℝ) := by
    have := (Nat.cast_le (α:=ℝ)).2 (by decide : (1+2+1).choose 2 ≤ (2*0+3+2+1).choose 2); linarith
  have hdc : ((1:ℕ):ℝ)+1 ≤ ((2*0+3:ℕ):ℝ)+1 := by norm_num
  have hdc' : 2*(((1+3).choose 2:ℕ):ℝ) ≤ 2*(((2*0+3+3).choose 2:ℕ):ℝ) := by
    have := (Nat.cast_le (α:=ℝ)).2 (by decide : (1+3).choose 2 ≤ (2*0+3+3).choose 2); linarith
  have hd : (((1:ℕ):ℝ)+1)*(2*(((1+3).choose 2:ℕ):ℝ)) ≤
      (((2*0+3:ℕ):ℝ)+1)*(2*(((2*0+3+3).choose 2:ℕ):ℝ)) :=
    mul_le_mul hdc hdc' (by positivity) (by positivity)
  have hE : 0 ≤ ((0:ℝ)*phiF 0 1 (Ustar n)+physRowConst ν*Real.sqrt (physRowConst ν^3))*‖h‖*(A*brk n 0) := by
    rw [zero_mul,zero_add]; positivity
  have hφU := phiF_ge_one hκ1 hμ1 hU0
  rw [eZ r]
  unfold selB
  by_cases hrT : Ustar n/n ≤ r
  · have hnT : (n:ℝ)*(Ustar n/n)=Ustar n := mul_div_cancel₀ _ hnr.ne'
    have hT0 : 0 ≤ Ustar n/n := div_nonneg hU0 hnr.le
    have hrTB : r-Ustar n/n ∈ Icc 0 B := ⟨by linarith,by linarith [hrB.2]⟩
    have htw := hTw _ hrTB
    rw [eZ] at htw
    have h1 := hl n M hε hs hn (d:=1) rfl Yf g (Yp:=Yp) cYp sYp cg (fun u => rfl) (s0:=sc 0) (r:=r)
      (T:=Ustar n/n) (Th:=Ustar n) (A:=A) (X:=X) hsc hT0 hnT.le hX htw (fun u _ => hXp u) h
    rw [hnT,show Ustar n/n*(n:ℝ)=Ustar n by rw [mul_comm]; exact hnT] at h1
    refine h1.trans (sel0_fin (abs_nonneg _) (abs_nonneg _) ?_ ?_ ?_ le_rfl hU0 le_rfl hE (by positivity) hc
      (by positivity) hd)
    · have : 0 ≤ ∫ u in (r-Ustar n/n)..r,‖g u‖ :=
        intervalIntegral.integral_nonneg (by linarith) fun u _ => norm_nonneg _
      positivity
    · exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hint _ hT0 hrT) hPc))
        (by positivity)
    · positivity
  · push Not at hrT
    have hnr' : (n:ℝ)*r ≤ Ustar n := by
      have := mul_lt_mul_of_pos_left hrT hnr
      rw [mul_div_cancel₀ _ hnr.ne'] at this; exact this.le
    have htw : TwoRd hν hε hs (duh (levGen hν hε hs (1+3) n (sc 0)) Yf (r-r)) ((n:ℝ)*r) 0 := by
      have z0 : Zs 0=0 := slabSum_zero hν hε hs b0 H sc a τ z χ S0 P 0
      rw [sub_self,← eZ,z0]; exact twoRd_zero hν hε hs _
    have h1 := hl n M hε hs hn (d:=1) rfl Yf g (Yp:=Yp) cYp sYp cg (fun u => rfl) (s0:=sc 0) (r:=r)
      (T:=r) (Th:=(n:ℝ)*r) (A:=0) (X:=X) hsc hrB.1 le_rfl hX htw (fun u _ => hXp u) h
    have hr0 := hrB.1
    have hφ := phiF_mono hκ1 hμ1 (by positivity) hnr'
    have hφ1 := phiF_ge_one hκ1 hμ1 (by positivity : (0:ℝ) ≤ n*r)
    refine h1.trans (sel0_fin (abs_nonneg _) (abs_nonneg _) ?_ ?_ ?_ ?_ (by positivity)
      (by rw [mul_comm]; exact hnr') hE (by positivity) hc (by positivity) hd)
    · have : 0 ≤ ∫ u in (r-r)..r,‖g u‖ :=
        intervalIntegral.integral_nonneg (by linarith) fun u _ => norm_nonneg _
      rw [zero_mul,zero_add]; positivity
    · rw [zero_mul,zero_add]
      have e := mul_le_mul_of_nonneg_left ((hint r hr0 le_rfl).trans
        (mul_le_mul_of_nonneg_right hrT.le hK0)) hPc
      have : 0 ≤ physRowConst ν*‖h‖ := by positivity
      nlinarith [mul_nonneg hA hbU]
    · positivity
    · have := pow_le_pow_left₀ (by linarith) hφ 3
      gcongr

end slab0

set_option maxHeartbeats 16000000 in
/-- **The selected-drift input `hS` of `grade_trial` at the first grade `i=0` is negligible along the
test sequence** (read-back item 2; `sel_grade`, `sel_slab0`, `test_coef_le`, le:gr-weak). -/
theorem sel0_seq (nS MS : ℕ → ℕ) [∀ k,NeZero (MS k)] (εS : ℕ → ℝ)
    (hn : Tendsto nS atTop atTop) {aM : ℝ} (haM : 0<aM) (hM : ∀ k,aM*(nS k:ℝ) ≤ MS k)
    (hε0 : ∀ k,0 ≤ εS k) (hs : ∀ k,3*εS k<(1:ℝ)^4) (hε : Tendsto εS atTop (𝓝 0)) {ℓ : ℝ}
    (hnε : Tendsto (fun k => (nS k:ℝ)*εS k^2) atTop (𝓝 ℓ))
    {C0 : ℝ} (hC0 : 0 ≤ C0) (hco : Coarse nS (fun k => Tst (nS k)^C0))
    (ι : ℕ → Type) [hι : ∀ k,Fintype (ι k)] (a τ : ∀ k,ι k → ℝ) (z : ∀ k,ι k → ℤ × ℤ)
    (hdat : ∀ᶠ k in atTop,TstarProps 1 C0 (nS k) (a k) (τ k) (z k)) {Cd : ℝ} (hCd : 0 ≤ Cd) :
    ∃ eS : ℕ → ℝ,Negl nS eS ∧ ∀ᶠ k in atTop,
      ∀ C : Matrix (SlabCoord (Site (nS k) (MS k))) (SlabCoord (Site (nS k) (MS k))) ℝ,
      SlotSymmetric (matSlot C) → ‖(WithLp.toLp 2 (matSlot C) : Ten (SlabCoord (Site (nS k) (MS k))) 2)‖=1 →
      ∀ r ∈ Icc 0 (testB (nS k)),
      ∀ (Eg : ∀ j,symmetricTensors (SlabCoord (Site (nS k) (MS k))) (2*j+1+1) ≃ₗ[ℂ]
          symmetricTensors (SlabCoord (Site (nS k) (MS k))) (2*j+1+1))
        {ρ : ℝ} {O : symmetricTensors (SlabCoord (Site (nS k) (MS k))) (2*1+1+1) →ₗ[ℂ]
          (Phase (nS k) (MS k) → ℂ)} {Q},
      DiagonalGradeEstimate (hartreeEnergyRoot (nS k) (MS k) one_pos zero_le_one (hε0 k) (hs k)) 1 1 (εS k) ρ O (Eg 1) Q →
      0 ≤ εS k*ρ → εS k*ρ ≤ 1/2 → ρ ≤ Real.exp (Cd*((mTest (nS k)+3:ℕ):ℝ)^4) →
      ∀ (x : gibbsPolynomialSpace (n:=nS k) (M:=MS k) one_pos zero_le_one (hε0 k) (2*(mStar (nS k)+1)))
        (h : ∀ j,SlotArray (SlabCoord (Site (nS k) (MS k))) (2*j+2)) (_ : ∀ j,SlotSymmetric (h j))
        (_ : ∀ j (hj : j ≤ mStar (nS k)),
          (slotObservable one_pos zero_le_one (hε0 k) (hartreeEnergyRoot (nS k) (MS k) one_pos zero_le_one (hε0 k) (hs k))
            (h j)).val=((grV (n:=nS k) (M:=MS k) one_pos zero_le_one (hε0 k) (mStar (nS k)) ⟨j+1,by omega⟩ x :
              gibbsPolynomialSpace (n:=nS k) (M:=MS k) one_pos zero_le_one (hε0 k) (2*(mStar (nS k)+1))) :
                MeasureTheory.Lp ℝ 2 (gibbs (nS k) (MS k) 1 1 (εS k)))) {N : ℝ},
      ‖(slotObservable one_pos zero_le_one (hε0 k) (d:=2*1) (hartreeEnergyRoot (nS k) (MS k) one_pos zero_le_one (hε0 k) (hs k)) (h 1)).val‖ ≤ N →
      ‖x‖+‖projW (n:=nS k) (M:=MS k) one_pos zero_le_one (hε0 k) (mStar (nS k))
          (ContinuousLinearMap.adjoint (kgV (n:=nS k) (M:=MS k) one_pos zero_le_one (hε0 k) (mStar (nS k)+1)) x)‖ ≤ N →
      |3*(nS k:ℝ)*εS k*(((2*1+2).factorial:ℝ)*∑ t,h 1 t*((Eg 1 ⟨selectedDrift (hartreeEnergyRoot (nS k) (MS k) one_pos zero_le_one (hε0 k) (hs k)) (hartreeEnergyRoot (nS k) (MS k) one_pos zero_le_one (hε0 k) (hs k))⁻¹
        (symC _ (sym_of_fixed (zTTr_fixed (hε0 k) (hs k) ((nS k:ℝ)*εS k^2) (Tst (nS k)^C0) (scTest (nS k)) (a k) (τ k) (z k) (testChi (testB (nS k))) C (testChi_cont _) (Pstar (nS k)) 0 r))).val,
        fun p t => selected_drift_symmetric _ _ (symC _ (sym_of_fixed (zTTr_fixed (hε0 k) (hs k) ((nS k:ℝ)*εS k^2) (Tst (nS k)^C0) (scTest (nS k)) (a k) (τ k) (z k) (testChi (testB (nS k))) C (testChi_cont _) (Pstar (nS k)) 0 r))).2 p t⟩).val t).re)| ≤ eS k*N := by
  classical
  obtain ⟨ℓ1,hℓ1⟩ := hnε.bddAbove_range
  have hnε1 : ∀ k,(nS k:ℝ)*εS k^2 ≤ ℓ1 := fun k => hℓ1 ⟨k,rfl⟩
  have hℓ10 : 0 ≤ ℓ1 := (by positivity : (0:ℝ) ≤ (nS 0:ℝ)*εS 0^2).trans (hnε1 0)
  have hM' : ∀ k,(nS k:ℝ) ≤ (1/aM)*MS k := fun k => by
    rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ haM,mul_comm]; exact hM k
  obtain ⟨E0,c,hE0,hE0s,hc,hdec⟩ := slab_position_decay_q one_pos (A:=1/aM) (by positivity)
  obtain ⟨Cg,hCg⟩ := gr_P_cost one_pos C0 hC0
  obtain ⟨Dχ,hDχ0,hDχ⟩ := chi0_deriv_bound
  set Bk : ℕ → ℝ := fun k => testB (nS k) with hBkd
  set mk : ℕ → ℕ := fun k => mTest (nS k) with hmkd
  set Pk : ℕ → ℕ := fun k => Pstar (nS k) with hPkd
  set Hk : ℕ → ℝ := fun k => Tst (nS k)^C0 with hHkd
  set b0k : ℕ → ℝ := fun k => (nS k:ℝ)*εS k^2 with hb0kd
  set TLk : ℕ → ℝ := fun k => ((mk k:ℝ)+2*Pk k+3)*(nS k*Bk k+2*Hk k) with hTLkd
  set CLk : ℕ → ℝ := fun k => testCL c (Hk k) (nS k) with hCLkd
  set pk : ℕ → ℝ := fun k => testp Cg (nS k) with hpkd
  set S0bk : ℕ → ℝ := fun k => |(nS k:ℝ)*εS k| * raiseCost 1 1 with hS0bd
  set sak : ℕ → ℝ := fun k => ∑ i,|a k i| with hsakd
  have hTst1 : ∀ k,1 ≤ Tst (nS k) := fun k => Real.one_le_exp (by
    have := cutU_nonneg (nS k); positivity)
  have hH0 : ∀ k,0 ≤ Hk k := fun k => Real.rpow_nonneg (by linarith [hTst1 k]) _
  -- the negligible bound
  obtain ⟨C1,hC1,hCL1,hCLc,hpc,-,hX1,-,hXc,hKrc,hqc,-⟩ :=
    test_scale_facts hn (ν:=1) hℓ10 εS hε0 hnε1 (Cg:=Cg) hc hDχ0 Hk hH0 hco
  have hsa : ∀ᶠ k in atTop,sak k ≤ Real.exp (C0*((cutDegree (nS k):ℝ)*cutU (nS k))) :=
    hdat.mono fun k hk => hk.2.2.1.trans (le_of_eq (by unfold Tst; rw [← Real.exp_mul,mul_comm]))
  have eK : ∀ᶠ j in atTop,(1:ℝ) ≤ cutDegree (nS j) := (cutDegree_seq hn).eventually (eventually_ge_atTop 1)
  have eN : ∀ᶠ j in atTop,1 ≤ nS j := hn.eventually (eventually_ge_atTop 1)
  have hB0 : ∀ j,0 ≤ testB (nS j) := fun j => by linarith [one_le_testB (nS j)]
  have hCLp : ∀ j,0 < testCL c (Hk j) (nS j) := fun j => lt_of_lt_of_le zero_lt_one (hCL1 j)
  have hQ : ∀ j,0 ≤ riseQ 1 (testCL c (Hk j) (nS j)) := fun j => by
    unfold riseQ; have := (mixed_cost_pos (ν:=1) (hCLp j)).le; have := physRowConst_nonneg 1; positivity
  set C2 : ℝ := ℓ1+146+C0 with hC2d
  have hneg := twoA_unif hn 1 (C1:=max C1 C2) (C2:=34) (le_max_of_le_left hC1) (by norm_num) hℓ10
    (fun j => mTest (nS j)) (fun j => Pstar (nS j)) (Eventually.of_forall fun j => mTest_lin _) (fun j => le_rfl)
    εS (fun j => testB (nS j)) (fun j => testCL c (Hk j) (nS j)) (fun j => testp Cg (nS j)) (fun _ => 1)
    (fun j => |(nS j:ℝ)*εS j| * raiseCost 1 1) (fun _ => 1) sak
    (fun j => testKr0 1 ℓ1 (testCL c (Hk j) (nS j)) (nS j))
    hε0 hnε1 hB0 hCLp hCLc (fun j => (Real.exp_pos _).le) hpc (fun _ => zero_le_one)
    (fun j => mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) (fun _ => zero_le_one) hX1 hXc
    ((Coarse.const hn 1).mono (Eventually.of_forall fun j => by simp))
    (fun j => sum_nonneg fun _ _ => abs_nonneg _)
    (fun j => by unfold testKr0; have := hB0 j; have := hQ j; positivity)
    (hKrc.mono fun j h => h.trans (exp_mul_mono (le_max_left _ _) (by
      have := cutU_nonneg (nS j); positivity)))
    ?_ (hqc.mono fun j h => h.trans (exp_mul_mono (le_max_left _ _) (by
      have := cutU_nonneg (nS j); positivity))) ?_ ?_
  rotate_left
  · -- the rises
    filter_upwards [eN] with j hN i hi
    exact (riseK_le (by omega) (hQ j) (hB0 j) (hnε1 j) i).trans
      (mul_le_mul_of_nonneg_right (by have : (i:ℝ) ≤ mTest (nS j) := by exact_mod_cast hi
                                      linarith) (Real.sqrt_nonneg _))
  · -- the first generator bound
    filter_upwards [hKrc,eN] with j hj hN i hi
    have hX : 0 ≤ 2*(physRowConst 1*physRowConst 1)*(13*EulerSum.mixedCost44 1 (testCL c (Hk j) (nS j))) := by
      have := (mixed_cost_pos (ν:=1) (hCLp j)).le; have := physRowConst_nonneg 1; positivity
    have hXQ : 2*(physRowConst 1*physRowConst 1)*(13*EulerSum.mixedCost44 1 (testCL c (Hk j) (nS j))) ≤
        riseQ 1 (testCL c (Hk j) (nS j)) := by unfold riseQ; linarith
    have e1 : εS j*Real.sqrt (2*(physRowConst 1*physRowConst 1)*(13*EulerSum.mixedCost44 1 (testCL c (Hk j) (nS j)))*
        (nS j*testB (nS j))) ≤ Real.sqrt (ℓ1*riseQ 1 (testCL c (Hk j) (nS j))*testB (nS j)) := by
      rw [← Real.sqrt_sq (hε0 j),← Real.sqrt_mul (sq_nonneg _)]
      refine Real.sqrt_le_sqrt ?_
      have hb := hB0 j
      have h1 : εS j^2*(2*(physRowConst 1*physRowConst 1)*(13*EulerSum.mixedCost44 1 (testCL c (Hk j) (nS j)))*
          (nS j*testB (nS j))) = ((nS j:ℝ)*εS j^2)*(2*(physRowConst 1*physRowConst 1)*
          (13*EulerSum.mixedCost44 1 (testCL c (Hk j) (nS j))))*testB (nS j) := by ring
      rw [h1]
      have := mul_le_mul (hnε1 j) hXQ hX hℓ10
      exact mul_le_mul_of_nonneg_right this hb
    have hi' : (((2*i+3:ℕ):ℝ)+1) ≤ 2*(mTest (nS j):ℝ)+4 := by
      have : (i:ℝ)+1 ≤ mTest (nS j) := by exact_mod_cast hi
      push_cast; linarith
    calc εS j*((((2*i+3:ℕ):ℝ)+1)*Real.sqrt (2*(physRowConst 1*physRowConst 1)*
          (13*EulerSum.mixedCost44 1 (testCL c (Hk j) (nS j)))*(nS j*testB (nS j))))
        = (((2*i+3:ℕ):ℝ)+1)*(εS j*Real.sqrt (2*(physRowConst 1*physRowConst 1)*
          (13*EulerSum.mixedCost44 1 (testCL c (Hk j) (nS j)))*(nS j*testB (nS j)))) := by ring
      _ ≤ (2*(mTest (nS j):ℝ)+4)*Real.sqrt (ℓ1*riseQ 1 (testCL c (Hk j) (nS j))*testB (nS j)) :=
          mul_le_mul hi' e1 (mul_nonneg (hε0 j) (Real.sqrt_nonneg _)) (by positivity)
      _ ≤ _ := hj.trans (exp_mul_mono (le_max_left _ _) (by have := cutU_nonneg (nS j); positivity))
  · -- the second generator bound
    filter_upwards [hsa,eK] with j hj hK i hi
    have hu := cutU_ge_one hK
    have hP := poly_mono_29 hK hu
    set K := (cutDegree (nS j):ℝ)
    set u := cutU (nS j)
    have hK0 : 0 ≤ K := by linarith
    have hKu : K*u ≤ 1+K^2*u := by nlinarith
    have hk1 : K ≤ 1+K^2*u := by linarith [hP.2.2]
    have hb : |(nS j:ℝ)*εS j^2| ≤ ℓ1 := by rw [abs_of_nonneg (by have := hε0 j; positivity)]; exact hnε1 j
    have hB : testB (nS j) ≤ 1+K := by have := testB_le (nS j); linarith
    have hm : ((2*i+4:ℕ):ℝ) ≤ 72*(1+K) := by
      have : (i:ℝ) ≤ mTest (nS j) := by exact_mod_cast hi
      have := mTest_lin (nS j); push_cast; linarith
    have hsa0 : 0 ≤ sak j := sum_nonneg fun _ _ => abs_nonneg _
    have e1 : |(nS j:ℝ)*εS j^2| * (testB (nS j)*(((2*i+4:ℕ):ℝ)*sak j)) ≤
        ℓ1*((1+K)*((72*(1+K))*Real.exp (C0*(K*u)))) :=
      mul_le_mul hb (mul_le_mul hB (mul_le_mul hm hj hsa0 (by positivity)) (by positivity)
        (by positivity)) (by have := hB0 j; positivity) hℓ10
    have f1 : ℓ1 ≤ Real.exp ℓ1 := le_exp_self_tE
    have f2 : 1+K ≤ Real.exp K := by linarith [Real.add_one_le_exp K]
    have f3 : 72*(1+K) ≤ Real.exp (72*(1+K)) := le_exp_self_tE
    have e2 : ℓ1*((1+K)*((72*(1+K))*Real.exp (C0*(K*u)))) ≤
        Real.exp ℓ1*(Real.exp K*(Real.exp (72*(1+K))*Real.exp (C0*(K*u)))) :=
      mul_le_mul f1 (mul_le_mul f2 (mul_le_mul f3 le_rfl (Real.exp_pos _).le (Real.exp_pos _).le)
        (by positivity) (Real.exp_pos _).le) (by positivity) (Real.exp_pos _).le
    rw [← Real.exp_add,← Real.exp_add,← Real.exp_add] at e2
    refine e1.trans (e2.trans (Real.exp_le_exp.2 ?_))
    have hq0 : 0 ≤ K^2*u := by positivity
    have h2 : ℓ1+(K+(72*(1+K)+C0*(K*u))) ≤ C2*(1+K^2*u) := by
      simp only [C2]; nlinarith
    exact h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  obtain ⟨Wt,hWtc,hWt0,hWtk⟩ := hneg
  obtain ⟨Cw,hCw,hgw⟩ := grWeak_all one_pos nS MS εS hn haM hM hε0 hs hε hnε
  obtain ⟨FS,hFSc,hFS0,hFSk⟩ := slabSum_coarse_seq one_pos nS MS εS hn haM hM hε0 hs hε hnε hC0 hco ι a τ z hdat
  obtain ⟨YS,hYSc,hYS0,hYSk⟩ := slab_coarse_seq one_pos nS MS εS hn haM hM hε0 hs hε hnε hC0 hco ι a τ z hdat
  obtain ⟨K2,κ1,μ1,hK2,hκ1,hμ1,hsel⟩ := sel_slab0 one_pos
  set FX : ℕ → ℝ := fun k => FS k+1 with hFXd
  have hFXc : Coarse nS FX := hFSc.add hn (Coarse.const hn 1)
  have hFX0 : ∀ k,0 ≤ FX k := fun k => by have := hFS0 k; simp only [FX]; linarith
  let Pc := physRowConst 1
  let fk : ℕ → ℝ := fun k => (((2*(mStar (nS k)+1)).factorial:ℕ):ℝ)
  let jmk : ℕ → ℝ := fun k => (((2*(mStar (nS k)+1)):ℕ):ℝ)
  let cMk : ℕ → ℝ := fun k => (((2*(mStar (nS k)+1)).choose 2:ℕ):ℝ)
  let sbk : ℕ → ℝ := fun k => Real.sqrt ((nS k:ℝ)*εS k^2)
  let abk : ℕ → ℝ := fun k => |(nS k:ℝ)*εS k^2|
  let P1k : ℕ → ℝ := fun k => (Pstar (nS k):ℝ)+1
  let eCk : ℕ → ℝ := fun k => Real.exp (Cw*((cutDegree (nS k):ℝ)+1)^5)
  let ρMk : ℕ → ℝ := fun k => Real.exp (Cd*((mStar (nS k):ℝ)+1)^4)
  let dc := driftCost 1 1
  let T1 : ℕ → ℝ := fun k => sbk k*(2*cMk k)*Pc*(P1k k*Wt k)
  let T2 : ℕ → ℝ := fun k => sbk k*(2*cMk k)*(Pc*Pc)*(abk k*(testp Cg (nS k)*(FX k+YS k)))+
    ℓ1*(jmk k*(2*cMk k))*((0*phiC 0 1+Pc*Real.sqrt (Pc^3))*(2*(P1k k*Wt k)))
  let T3 : ℕ → ℝ := fun k => ℓ1*(jmk k*(2*cMk k))*(K2*phiC κ1 μ1^3*FX k)
  let Q1 : ℕ → ℝ := fun k => 3*Real.sqrt 2*fk k*(1+3*cMk k*Pc^2)*T1 k
  let Q2 : ℕ → ℝ := fun k => 3*Real.sqrt 2*fk k*(1+3*cMk k*Pc^2)*T2 k+
    9*Real.sqrt 2*fk k*cMk k*(Pc^2)^2*sbk k*T3 k+3*fk k*T3 k*eCk k
  let Q3 : ℕ → ℝ := fun k => 3*Real.sqrt 2*fk k*cMk k*Pc^2*(2*(dc*FS k))*ℓ1*ρMk k
  -- coarseness
  have cf : Coarse nS fk := (coarse_mStar_fact nS hn 0).mono (Eventually.of_forall fun k => le_of_eq (by simp [fk]))
  have cjm : Coarse nS jmk := cf.mono (Eventually.of_forall fun k => by
    simp only [jmk,fk]; rw [abs_of_nonneg (Nat.cast_nonneg _),abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast Nat.self_le_factorial _)
  have ccM : Coarse nS cMk := cf.mono (Eventually.of_forall fun k => by
    simp only [cMk,fk]; rw [abs_of_nonneg (Nat.cast_nonneg _),abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast choose_le_factorial _ _)
  have csb : Coarse nS sbk := (Coarse.const hn (Real.sqrt ℓ1)).mono (Eventually.of_forall fun k => by
    simp only [sbk]; rw [abs_of_nonneg (Real.sqrt_nonneg _),abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (hnε1 k))
  have cab : Coarse nS abk := (Coarse.const hn ℓ1).mono (Eventually.of_forall fun k => by
    simp only [abk]; rw [abs_abs,abs_of_nonneg hℓ10,abs_of_nonneg (by have := hε0 k; positivity)]
    exact hnε1 k)
  have cP1 : Coarse nS P1k := coarse_Pstar1 hn
  have ceC : Coarse nS eCk := coarse_expK5 hn hCw
  have cρM : Coarse nS ρMk := coarse_mStar_exp nS hn hCd
  have cT1 : Coarse nS T1 := ((csb.mul hn ((Coarse.const hn 2).mul hn ccM)).mul hn (Coarse.const hn Pc)).mul hn
    (cP1.mul hn hWtc)
  have cT2 : Coarse nS T2 := (((csb.mul hn ((Coarse.const hn 2).mul hn ccM)).mul hn (Coarse.const hn (Pc*Pc))).mul hn
    (cab.mul hn (hpc.mul hn (hFXc.add hn hYSc)))).add hn (((Coarse.const hn ℓ1).mul hn
      (cjm.mul hn ((Coarse.const hn 2).mul hn ccM))).mul hn ((Coarse.const hn (0*phiC 0 1+Pc*Real.sqrt (Pc^3))).mul hn
        ((Coarse.const hn 2).mul hn (cP1.mul hn hWtc))))
  have cT3 : Coarse nS T3 := ((Coarse.const hn ℓ1).mul hn (cjm.mul hn ((Coarse.const hn 2).mul hn ccM))).mul hn
    ((Coarse.const hn (K2*phiC κ1 μ1^3)).mul hn hFXc)
  have cA : Coarse nS (fun k => 1+3*cMk k*Pc^2) :=
    (Coarse.const hn 1).add hn (((Coarse.const hn 3).mul hn ccM).mul hn (Coarse.const hn (Pc^2)))
  have cQ1 : Coarse nS Q1 := (((Coarse.const hn (3*Real.sqrt 2)).mul hn cf).mul hn cA).mul hn cT1
  have cQ2 : Coarse nS Q2 := (((((Coarse.const hn (3*Real.sqrt 2)).mul hn cf).mul hn cA).mul hn cT2).add hn
    (((((Coarse.const hn (9*Real.sqrt 2)).mul hn cf).mul hn ccM).mul hn (Coarse.const hn ((Pc^2)^2))).mul hn csb
      |>.mul hn cT3)).add hn (((Coarse.const hn 3).mul hn cf).mul hn cT3 |>.mul hn ceC)
  have cQ3 : Coarse nS Q3 := ((((((Coarse.const hn (3*Real.sqrt 2)).mul hn cf).mul hn ccM).mul hn
    (Coarse.const hn (Pc^2))).mul hn ((Coarse.const hn 2).mul hn ((Coarse.const hn dc).mul hn hFSc))).mul hn
      (Coarse.const hn ℓ1)).mul hn cρM
  refine ⟨fun k => brk (nS k) (Ustar (nS k))*Q1 k+(1+Ustar (nS k))^10/Real.sqrt (nS k)*Q2 k+εS k*Q3 k,
    (((negl_brkU hn).mul_coarse hn cQ1).add hn ((negl_gU hn).mul_coarse hn cQ2)).add hn
      ((negl_eps hn hℓ10 hnε1).mul_coarse hn cQ3),?_⟩
  have e1 : ∀ᶠ k in atTop,1 ≤ nS k := hn.eventually (eventually_ge_atTop 1)
  have e4 : ∀ᶠ k in atTop,εS k ≤ E0 := hε.eventually (Iic_mem_nhds hE0)
  have e5 : ∀ᶠ k in atTop,εS k ≤ 1 := hε.eventually (Iic_mem_nhds one_pos)
  filter_upwards [e1,e4,e5,hdat,hWtk,hgw,hFSk,hYSk] with k h1 h4 h5 hd hWk hgk hFk hYk
  intro C hCs hC1 r hr Eg ρ O Q hD hερ0 hερ hρ x h hhs hobs N hN1 hN2
  have hn0 : 0 < nS k := h1
  have hnr : (1:ℝ) ≤ nS k := by exact_mod_cast h1
  have hnr0 : (0:ℝ) < nS k := by linarith
  have hB1 : 1 ≤ Bk k := one_le_testB _
  have hBp : 0 < Bk k := by linarith
  obtain ⟨h2T,happ,hsa',hτ',hρ1,hρ2⟩ := hd
  have hH := hH0 k
  have decayL : ∀ u ∈ Icc (0:ℝ) (TLk k),positionMaximum (hartreeEnergyRoot (nS k) (MS k) one_pos zero_le_one (hε0 k) (hs k))
      (hartreeEnergyRoot (nS k) (MS k) one_pos zero_le_one (hε0 k) (hs k))⁻¹ u ≤ CLk k*(1+u)^(-((7:ℝ)/6)) := by
    intro u hu
    exact hdec (TLk k/nS k) (by simp only [TLk]; positivity) (nS k) (MS k) (hM' k) (εS k) (hε0 k) h4 (hs k) u hu.1
      (by rw [div_mul_cancel₀ _ hnr0.ne']; exact hu.2)
  have hlogT : 0 ≤ Real.log (2+Tst (nS k)) := Real.log_nonneg (by linarith [hTst1 k])
  have hpk : ∀ i ≤ mk k,∀ v,‖grP (hartreeEnergyRoot (nS k) (MS k) one_pos zero_le_one (hε0 k) (hs k)) (Hk k) (a k) (τ k)
      (z k) (2*i+4) v‖ ≤ pk k*‖v‖ := by
    intro i hi v
    have hop := hCg (Tst (nS k)) h2T (a k) (τ k) (z k) (2*i+4) hsa' hτ' (nS k) (MS k) (hε0 k) (hs k)
    refine ((ContinuousLinearMap.le_opNorm _ v).trans (mul_le_mul_of_nonneg_right (hop.trans ?_) (norm_nonneg _)))
    refine Real.exp_le_exp.2 ?_
    have hj : (((2*i+4:ℕ):ℝ)+1) ≤ ((2*mk k+5:ℕ):ℝ) := by
      have : 2*i+4+1 ≤ 2*mk k+5 := by omega
      exact_mod_cast this
    have hj0 : (0:ℝ) ≤ ((2*i+4:ℕ):ℝ)+1 := by positivity
    have hm0' : 0 ≤ max Cg 0 := le_max_right _ _
    calc Cg*(((2*i+4:ℕ):ℝ)+1)*Real.log (2+Tst (nS k)) ≤ max Cg 0*(((2*i+4:ℕ):ℝ)+1)*Real.log (2+Tst (nS k)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hj0) hlogT
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hj hm0') hlogT
  have hp0 : 0 ≤ pk k := (Real.exp_pos _).le
  have hUB : Ustar (nS k) ≤ nS k*Bk k := (Ustar_le_self hnr).trans (le_mul_of_one_le_right hnr0.le hB1)
  have hCL : 0 < CLk k := Real.exp_pos _
  have hχc : Continuous (testChi (Bk k)) :=
    continuous_iff_continuousAt.2 fun r => (testChi_hasDerivAt (Bk k) r).continuousAt
  have hmS := mTest_le (nS k)
  have hsqn : 0 < Real.sqrt (nS k) := Real.sqrt_pos.2 hnr0
  have hWk0 := hWt0 k
  have hR0 : 0 ≤ Wt k/Real.sqrt (nS k) := div_nonneg hWk0 hsqn.le
  have hTw := twoRd_test_slab one_pos (hε0 k) (hs k) hn0 (Sum.inl (0,0)) (b0k k) (Hk k) (scTest (nS k)) (a k) (τ k)
    (z k) hχc (WithLp.toLp 2 (matSlot C)) hCs (mk k) (Pk k) (C:=CLk k) (B:=Bk k) (p:=pk k) (Xχ:=1) (Tst:=TLk k) rfl hH
    hτ' (scTest_nonneg _) hCL hBp.le hp0 hpk (fun u => testChi_abs_le _ _) le_rfl decayL hUB
    (R:=Wt k/Real.sqrt (nS k)) (fun i hi l hl => by
      rw [hC1,le_div_iff₀ hsqn,mul_comm]; exact hWk i hi l hl)
  have hFk' : ∀ j ≤ mTest (nS k),∀ u ∈ Icc 0 (testB (nS k)),‖slabSum one_pos (hε0 k) (hs k) ((nS k:ℝ)*εS k^2)
      (Tst (nS k)^C0) (scTest (nS k)) (a k) (τ k) (z k) (testChi (testB (nS k)))
      ((((nS k:ℝ)*εS k) • riseL (hartreeEnergyRoot (nS k) (MS k) one_pos zero_le_one (hε0 k) (hs k))⁻¹ 1)
        (WithLp.toLp 2 (matSlot C))) (Pstar (nS k)) j u‖ ≤ FS k := fun j hj u hu => by
    have := hFk (WithLp.toLp 2 (matSlot C)) hCs hC1 j hj u hu
    have h0 : (0:ℝ) ≤ Real.sqrt (nS k)*‖cSum (j:=2*j+4) (energyDriftMatrix (hartreeEnergyRoot (nS k) (MS k) one_pos
      zero_le_one (hε0 k) (hs k)))ᵀ (slabSum one_pos (hε0 k) (hs k) ((nS k:ℝ)*εS k^2)
      (Tst (nS k)^C0) (scTest (nS k)) (a k) (τ k) (z k) (testChi (testB (nS k)))
      ((((nS k:ℝ)*εS k) • riseL (hartreeEnergyRoot (nS k) (MS k) one_pos zero_le_one (hε0 k) (hs k))⁻¹ 1)
        (WithLp.toLp 2 (matSlot C))) (Pstar (nS k)) j u)‖ := by positivity
    linarith
  have hYk' : ∀ u ∈ Icc 0 (testB (nS k)),‖recSlab (hartreeEnergyRoot (nS k) (MS k) one_pos zero_le_one (hε0 k) (hs k))
      (hartreeEnergyRoot (nS k) (MS k) one_pos zero_le_one (hε0 k) (hs k))⁻¹ (εS k) ((nS k:ℝ)*εS k^2)
      (Tst (nS k)^C0) (scTest (nS k)) (a k) (τ k) (z k) (testChi (testB (nS k)))
      ((((nS k:ℝ)*εS k) • riseL (hartreeEnergyRoot (nS k) (MS k) one_pos zero_le_one (hε0 k) (hs k))⁻¹ 1)
        (WithLp.toLp 2 (matSlot C))) 0 (Pstar (nS k)) u‖ ≤ YS k := fun u hu => by
    have := hYk (WithLp.toLp 2 (matSlot C)) hCs hC1 0 (Nat.zero_le _) (Pstar (nS k)) le_rfl u hu
    have h0 : (0:ℝ) ≤ Real.sqrt (nS k)*‖cSum (j:=2*0+4) (energyDriftMatrix (hartreeEnergyRoot (nS k) (MS k) one_pos
      zero_le_one (hε0 k) (hs k)))ᵀ (recSlab (hartreeEnergyRoot (nS k) (MS k) one_pos zero_le_one (hε0 k) (hs k))
      (hartreeEnergyRoot (nS k) (MS k) one_pos zero_le_one (hε0 k) (hs k))⁻¹ (εS k) ((nS k:ℝ)*εS k^2)
      (Tst (nS k)^C0) (scTest (nS k)) (a k) (τ k) (z k) (testChi (testB (nS k)))
      ((((nS k:ℝ)*εS k) • riseL (hartreeEnergyRoot (nS k) (MS k) one_pos zero_le_one (hε0 k) (hs k))⁻¹ 1)
        (WithLp.toLp 2 (matSlot C))) 0 (Pstar (nS k)) u)‖ := by positivity
    linarith
  have hsl := hsel (nS k) (MS k) (hε0 k) (hs k) hn0 (b0k k) (Hk k) (scTest (nS k)) (a k) (τ k) (z k) hχc
    (WithLp.toLp 2 (matSlot C)) hCs (Pk k) (B:=Bk k) (p:=pk k)
    (A:=(((Pk k:ℕ):ℝ)+1)*(Wt k/Real.sqrt (nS k))) (X:=FX k) (Y:=YS k) (r:=r) (scTest_nonneg _ _) hp0
    (by positivity) (hFX0 k) hr (hpk 0 (Nat.zero_le _))
    (fun u hu => hTw 0 (Nat.zero_le _) u hu)
    (fun u hu => (hFk' 0 (Nat.zero_le _) u hu).trans (by simp only [FX]; linarith))
    (fun u => by rw [hC1,mul_one]; exact (testChi_abs_le _ _).trans (by have := hFS0 k; simp only [FX]; linarith)) hYk'
  have hdc : 0 ≤ dc := zero_le_one.trans (drift_cost_one zero_le_one)
  have hβ : ‖(energyDriftMatrix (hartreeEnergyRoot (nS k) (MS k) one_pos zero_le_one (hε0 k) (hs k)))ᵀ‖ ≤ dc := by
    rw [transpose_norm192]
    exact op192 hdc (energy_drift_bound one_pos zero_le_one (hε0 k) (hs k))
  have hPc0 : 0 ≤ Pc := physRowConst_nonneg 1
  have hFSk0 := hFS0 k
  have hN0 : 0 ≤ N := (norm_nonneg _).trans hN1
  have hΛ0 : 0 ≤ (Real.sqrt (nS k))⁻¹*eCk k := by simp only [eCk]; positivity
  have hρM : εS k*ρ ≤ εS k*ρMk k := by
    refine mul_le_mul_of_nonneg_left (hρ.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hCd))) (hε0 k)
    have : ((mTest (nS k)+3:ℕ):ℝ) ≤ (mStar (nS k):ℝ)+1 := by
      have : mTest (nS k)+3 ≤ mStar (nS k)+1 := by omega
      exact_mod_cast this
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) this 4
  have hfac : ∀ q,q ≤ 2*(mStar (nS k)+1) → Real.sqrt ((q.factorial:ℕ):ℝ) ≤ fk k ∧ ((q.factorial:ℕ):ℝ) ≤ fk k := by
    intro q hq
    have h1 : (1:ℝ) ≤ ((q.factorial:ℕ):ℝ) := by exact_mod_cast Nat.factorial_pos q
    have h2 : ((q.factorial:ℕ):ℝ) ≤ fk k := by
      show ((q.factorial:ℕ):ℝ) ≤ (((2*(mStar (nS k)+1)).factorial:ℕ):ℝ)
      exact_mod_cast Nat.factorial_le hq
    refine ⟨le_trans ?_ h2,h2⟩
    calc Real.sqrt ((q.factorial:ℕ):ℝ) ≤ Real.sqrt (((q.factorial:ℕ):ℝ)*((q.factorial:ℕ):ℝ)) :=
          Real.sqrt_le_sqrt (by nlinarith)
      _ = _ := Real.sqrt_mul_self (by linarith)
  obtain ⟨hsjf,-⟩ := hfac (2*1+2) (by omega)
  obtain ⟨-,hjff⟩ := hfac (2*1+1+1) (by omega)
  have hsb : sbk k = Real.sqrt (nS k)*εS k := by
    simp only [sbk]; rw [Real.sqrt_mul (Nat.cast_nonneg _),Real.sqrt_sq (hε0 k)]
  have hφ1 := phiC_nonneg hκ1 hμ1
  have hφ2 := phiC_nonneg (le_refl (0:ℝ)) one_pos
  have hT30 : 0 ≤ T3 k := by simp only [T3,jmk,cMk]; have := hFX0 k; positivity
  have hZ := sym_of_fixed (zTTr_fixed (hε0 k) (hs k) ((nS k:ℝ)*εS k^2) (Tst (nS k)^C0) (scTest (nS k)) (a k) (τ k)
    (z k) (testChi (testB (nS k))) C (testChi_cont _) (Pstar (nS k)) 0 r)
  have hg := sel_grade hD (h 1) (zTTr (hε0 k) (hs k) ((nS k:ℝ)*εS k^2) (Tst (nS k)^C0) (scTest (nS k)) (a k)
    (τ k) (z k) (testChi (testB (nS k))) C (Pstar (nS k)) 0 r) hZ
    (fun p t => selected_drift_symmetric _ _ (symC _ hZ).2 p t)
    (hsl (WithLp.toLp 2 (h 1))) (hsl (apR (hartreeEnergyRoot (nS k) (MS k) one_pos zero_le_one (hε0 k) (hs k))⁻¹
      (WithLp.toLp 2 (h 1))))
  refine hg.trans ?_
  have hcomb := sel_combine (jf:=(((2*1+1+1).factorial:ℕ):ℝ))
    (sj:=Real.sqrt (((2*1+2).factorial:ℕ):ℝ)) (hn:=Real.sqrt (∑ t,h 1 t^2)) (N:=N) (ε:=εS k)
    (nε:=(nS k:ℝ)*εS k) (e2:=εS k^2*ρ)
    (a1:=selA1 1 (nS k) 0 0 0 1 (εS k) (b0k k) (pk k) ((((Pk k:ℕ):ℝ)+1)*(Wt k/Real.sqrt (nS k))) (FX k) (YS k))
    (a2:=selA2 1 (nS k) 0 K2 κ1 μ1 (εS k) (FX k))
    (S1:=selB 1 (nS k) 0 0 K2 κ1 μ1 0 1 (εS k) (b0k k) (pk k) ((((Pk k:ℕ):ℝ)+1)*(Wt k/Real.sqrt (nS k))) (FX k) (YS k) ‖(WithLp.toLp 2 (h 1) : Ten (SlabCoord (Site (nS k) (MS k))) (1+3))‖ (dRead (hartreeEnergyRoot (nS k) (MS k) one_pos zero_le_one (hε0 k) (hs k)) (WithLp.toLp 2 (h 1) : Ten (SlabCoord (Site (nS k) (MS k))) (1+3))))
    (S2:=selB 1 (nS k) 0 0 K2 κ1 μ1 0 1 (εS k) (b0k k) (pk k) ((((Pk k:ℕ):ℝ)+1)*(Wt k/Real.sqrt (nS k))) (FX k) (YS k) ‖(apR (hartreeEnergyRoot (nS k) (MS k) one_pos zero_le_one (hε0 k) (hs k))⁻¹ (WithLp.toLp 2 (h 1) : Ten (SlabCoord (Site (nS k) (MS k))) (1+3)))‖ (dRead (hartreeEnergyRoot (nS k) (MS k) one_pos zero_le_one (hε0 k) (hs k)) (apR (hartreeEnergyRoot (nS k) (MS k) one_pos zero_le_one (hε0 k) (hs k))⁻¹ (WithLp.toLp 2 (h 1) : Ten (SlabCoord (Site (nS k) (MS k))) (1+3)))))
    (dh:=dRead (hartreeEnergyRoot (nS k) (MS k) one_pos zero_le_one (hε0 k) (hs k)) (WithLp.toLp 2 (h 1) : Ten (SlabCoord (Site (nS k) (MS k))) (1+3))) (hn':=‖(apR (hartreeEnergyRoot (nS k) (MS k) one_pos zero_le_one (hε0 k) (hs k))⁻¹ (WithLp.toLp 2 (h 1) : Ten (SlabCoord (Site (nS k) (MS k))) (1+3)))‖) (dh':=dRead (hartreeEnergyRoot (nS k) (MS k) one_pos zero_le_one (hε0 k) (hs k)) (apR (hartreeEnergyRoot (nS k) (MS k) one_pos zero_le_one (hε0 k) (hs k))⁻¹ (WithLp.toLp 2 (h 1) : Ten (SlabCoord (Site (nS k) (MS k))) (1+3))))
    (sn:=‖selR (hartreeEnergyRoot (nS k) (MS k) one_pos zero_le_one (hε0 k) (hs k)) (hartreeEnergyRoot (nS k) (MS k) one_pos zero_le_one (hε0 k) (hs k))⁻¹ (zTTr (hε0 k) (hs k) ((nS k:ℝ)*εS k^2) (Tst (nS k)^C0) (scTest (nS k)) (a k)
      (τ k) (z k) (testChi (testB (nS k))) C (Pstar (nS k)) 0 r)‖)
    (c2:=(((3+1).choose 2:ℕ):ℝ)) (Pc2:=Pc^2) (Λ:=(Real.sqrt (nS k))⁻¹*eCk k) (BX:=2*(dc*FS k))
    (Real.sqrt_nonneg _) (by rw [Real.mul_self_sqrt (Nat.cast_nonneg _)]) (Real.sqrt_nonneg _) hN0
    (by have := mul_nonneg (hε0 k) hερ0; nlinarith)
    (selA1_nonneg _ _ (le_refl (0:ℝ)) (le_refl (0:ℝ)) one_pos hp0 (by positivity) (hFX0 k) (hYS0 k))
    (selA2_nonneg _ _ hK2 hκ1 hμ1 (hFX0 k)) (Nat.cast_nonneg _) (by positivity) hΛ0 (by positivity)
    (test_coef_le (hε0 k) hD hερ (hhs 1) hN1)
    (le_of_eq (by rw [selB_eq,norm_toLp_eq])) (le_of_eq (selB_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _))
    ((hgk x h hhs hobs 0 (by omega)).trans (mul_le_mul_of_nonneg_right hN2 hΛ0))
    (by
      have := apR_norm_le one_pos (hε0 k) (hs k) (k:=3) (WithLp.toLp 2 (h 1))
      have hnorm : ‖(WithLp.toLp 2 (h 1) : Ten (SlabCoord (Site (nS k) (MS k))) (3+1))‖ =
          Real.sqrt (∑ t,h 1 t^2) := norm_toLp_eq _
      rw [hnorm] at this
      calc _ ≤ _ := this
        _ = _ := by ring)
    (dRead_le_norm one_pos (hε0 k) (hs k) _) (norm_nonneg _)
    ((selR_norm_le one_pos (hε0 k) (hs k) (k:=3) hβ _).trans (by
      have hz := hFk' 0 (Nat.zero_le _) r hr
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hz hdc) two_pos.le) (by positivity)) (Nat.cast_nonneg _)))
  refine hcomb.trans ?_
  have hbr := sel_bracket_le (sj:=Real.sqrt (((2*1+2).factorial:ℕ):ℝ))
    (jf:=(((2*1+1+1).factorial:ℕ):ℝ)) (ε:=εS k) (nε:=(nS k:ℝ)*εS k) (e2:=εS k^2*ρ)
    (a1:=selA1 1 (nS k) 0 0 0 1 (εS k) (b0k k) (pk k) ((((Pk k:ℕ):ℝ)+1)*(Wt k/Real.sqrt (nS k))) (FX k) (YS k))
    (a2:=selA2 1 (nS k) 0 K2 κ1 μ1 (εS k) (FX k))
    (c2:=(((3+1).choose 2:ℕ):ℝ)) (Pc2:=Pc^2) (Λ:=(Real.sqrt (nS k))⁻¹*eCk k) (BX:=2*(dc*FS k))
    (f:=fk k) (bU:=brk (nS k) (Ustar (nS k))) (gU:=(1+Ustar (nS k))^10/Real.sqrt (nS k))
    (T1:=T1 k) (T2:=T2 k) (T3:=T3 k) (cM:=cMk k) (sb:=sbk k) (V:=(1+Ustar (nS k))^10) (eC:=eCk k) (L:=ℓ1)
    (ρM:=ρMk k) (Real.sqrt_nonneg _) hsjf (Nat.cast_nonneg _) hjff
    (selA1_nonneg _ _ (le_refl (0:ℝ)) (le_refl (0:ℝ)) one_pos hp0 (by positivity) (hFX0 k) (hYS0 k))
    (selA1_le (jm:=2*(mStar (nS k)+1)) hnr (hε0 k) rfl (hnε1 k) (le_refl (0:ℝ)) (le_refl (0:ℝ)) one_pos hp0 (hFX0 k) (hYS0 k) (by positivity) hR0 rfl
      (mul_div_cancel₀ _ hsqn.ne') (by omega))
    (selA2_nonneg _ _ hK2 hκ1 hμ1 (hFX0 k)) (selA2_le (jm:=2*(mStar (nS k)+1)) (hnε1 k) hK2 hκ1 hμ1 (hFX0 k) (by omega)) hT30 (hε0 k) h5
    (le_of_eq (by rw [hsb]; field_simp)) (by ring) hΛ0
    (by rw [show εS k^2*ρ = εS k*(εS k*ρ) by ring]; exact mul_nonneg (hε0 k) hερ0)
    (by
      calc |(nS k:ℝ)*εS k| *(εS k^2*ρ) = ((nS k:ℝ)*εS k^2)*(εS k*ρ) := by
            rw [abs_of_nonneg (by have := hε0 k; positivity)]; ring
        _ ≤ ℓ1*(εS k*ρMk k) := mul_le_mul (hnε1 k) hρM hερ0 hℓ10
        _ = _ := by ring)
    (Nat.cast_nonneg _) (choose_cast_le (a:=3+1) (b:=2*(mStar (nS k)+1)) (by omega)) (by positivity) (by positivity)
  refine (mul_le_mul_of_nonneg_left hbr hN0).trans (le_of_eq ?_)
  beta_reduce
  ring

end
end SlabHeat3D
