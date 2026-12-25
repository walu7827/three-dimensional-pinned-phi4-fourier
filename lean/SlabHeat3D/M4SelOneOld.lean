import SlabHeat3D.M4TwoOld
import SlabHeat3D.M4TwoMeet
import SlabHeat3D.M4SelOff

/-!
# M4: one new and one old leg read: the rise leg reconnects to the previous level

growing.tex, proof of le:gr-identities: "When one new and one old leg are read and `i>0`, reading
the rise leg and the old leg at the previous level gains `n^{-1/2}` (Lemma twoleg)." The read new
leg carries the column `a_l` of the rise at the site `l`, whose slot in the previous tensor is
the momentum slot `p_l`. Reading the new slot with the unit column at the reference label and the
old slot with `c` is reading the previous tensor at its momentum slot (unit column at `p_l`) and
at the same old slot (`qRead_new_old`):

* `qReadFun_two`: a two-slot reading as a full-array formula;
* `qRead_new_old`: `‖Q_{(σk,σ(m+3))}(e_d,c)_i riseTen a σ l‖=‖Q_{(0,m+1)}(e_{p_l},c)_i a‖`;
* `readM_meet_one`: the reading of an insertion at one marked new slot expands over the base
  sites `l` with the coefficients `e_0(l)·c_0(i)`.
-/

namespace SlabHeat3D.Tensor
open Function Finset FiniteMin
open scoped Matrix

variable {J : Type*} [Fintype J] [DecidableEq J] {j : ℕ}

theorem splitM_symm_pair (s : Fin 2 → Fin j) (hs : Injective s) (y : Fin 2 → J) (a : Fin j → J) :
    (splitM s hs).symm (y,(splitM s hs a).2)=update (update a (s 0) (y 0)) (s 1) (y 1) := by
  have n01 : s 0 ≠ s 1 := hs.ne (by decide)
  funext r
  by_cases h : r ∈ Set.range s
  · obtain ⟨k,rfl⟩ := h
    rw [splitM_symm_slot]
    fin_cases k
    · simp [update_of_ne n01]
    · simp
  · have h0 : r ≠ s 0 := fun e => h ⟨0,e.symm⟩
    have h1 : r ≠ s 1 := fun e => h ⟨1,e.symm⟩
    rw [splitM_symm_rest s hs y _ ⟨r,h⟩,splitM_snd,update_of_ne h1,update_of_ne h0]

/-- **A two-slot reading, put back at the reference label, as a full-array formula.** -/
theorem qReadFun_two (s : Fin 2 → Fin j) (hs : Injective s) {ι : Type*} (d0 : J) (c : Fin 2 → ι → J → ℝ)
    (i : ι) (K : Ten J j) (a : Fin j → J) :
    qReadFun s hs d0 c i K a=if a (s 0)=d0 ∧ a (s 1)=d0 then
      ∑ y0,∑ y1,c 0 i y0*c 1 i y1*K.ofLp (update (update a (s 0) y0) (s 1) y1) else 0 := by
  have hc : (splitM s hs a).1=(fun _ => d0) ↔ (a (s 0)=d0 ∧ a (s 1)=d0) := by
    constructor
    · intro h
      exact ⟨by rw [← splitM_fst s hs a 0,h],by rw [← splitM_fst s hs a 1,h]⟩
    · rintro ⟨h0,h1⟩
      funext k; fin_cases k
      · simpa [splitM_fst] using h0
      · simpa [splitM_fst] using h1
  unfold qReadFun readM
  simp only [hc]
  split_ifs
  · rw [← (piFinTwoEquiv fun _ => J).symm.sum_comp,Fintype.sum_prod_type]
    refine sum_congr rfl fun y0 _ => sum_congr rfl fun y1 _ => ?_
    rw [Fin.prod_univ_two,splitM_symm_pair]
    simp
  · rfl

end SlabHeat3D.Tensor

namespace SlabHeat3D
open Finset Function Tensor
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {I : Type*} [Fintype I] [DecidableEq I] {d : ℕ}
local notation "J" => SlabCoord I

/-- A new slot and an old slot of the risen tensor. -/
def oneOld (σ : Equiv.Perm (Fin (d+3))) (k1 : Fin 3) (m : Fin d) : Fin 2 → Fin (d+3) :=
  ![riseSlots σ k1,riseRest σ m]

theorem oneOld_inj (σ : Equiv.Perm (Fin (d+3))) (k1 : Fin 3) (m : Fin d) : Injective (oneOld σ k1 m) := by
  intro a b e
  fin_cases a <;> fin_cases b
  · rfl
  · exact absurd e.symm (rest_ne_slots σ m k1)
  · exact absurd e (rest_ne_slots σ m k1)
  · rfl

/-- The momentum slot and the same old slot of the previous tensor. -/
def prevOne (m : Fin d) : Fin 2 → Fin (d+1) := ![0,m.succ]

theorem prevOne_inj (m : Fin d) : Injective (prevOne m) := by
  intro a b e
  fin_cases a <;> fin_cases b
  · rfl
  · exact absurd e.symm (Fin.succ_ne_zero m)
  · exact absurd e (Fin.succ_ne_zero m)
  · rfl

theorem sum_single_mul (x : J) (f : J → ℝ) : ∑ y,(Pi.single x (1:ℝ) : J → ℝ) y*f y=f x := by
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ hy; simp [hy]
  · simp

/-- **The new slot read with the unit column, the old slot with `c`, is the previous tensor read
at its momentum slot `p_l` and the same old slot.** -/
theorem qRead_new_old (a : SlotArray J (d+1)) (σ : Equiv.Perm (Fin (d+3))) (dd : J) (k1 : Fin 3) (m : Fin d)
    {ι : Type*} (c cp : Fin 2 → ι → J → ℝ) (i : ι) (l : I)
    (hc0 : c 0 i=Pi.single dd 1) (hcp0 : cp 0 i=Pi.single (.inr l) 1) (hcp1 : cp 1 i=c 1 i) :
    ‖qReadM (oneOld σ k1 m) (oneOld_inj σ k1 m) dd c i (riseTen a σ dd l)‖^2=
      ‖qReadM (prevOne m) (prevOne_inj m) dd cp i (WithLp.toLp 2 a : Ten J (d+1))‖^2 := by
  set G : (Fin d → J) → ℝ := fun u => ∑ y,c 1 i y*a (slotCons (.inr l) (update u m y))
  have hL : ∀ t : Fin (d+3) → J,qReadFun (oneOld σ k1 m) (oneOld_inj σ k1 m) dd c i (riseTen a σ dd l) t=
      if (∀ k : Fin 3,t (riseSlots σ k)=dd) ∧ t (riseRest σ m)=dd then G (fun m' => t (riseRest σ m')) else 0 := by
    intro t
    rw [qReadFun_two]
    have e0 : oneOld σ k1 m 0=riseSlots σ k1 := rfl
    have e1 : oneOld σ k1 m 1=riseRest σ m := rfl
    simp only [e0,e1,hc0,mul_assoc,← Finset.mul_sum,sum_single_mul]
    by_cases h1 : t (riseSlots σ k1)=dd ∧ t (riseRest σ m)=dd
    · rw [if_pos h1,update_eq_self_iff.2 h1.1.symm]
      have hk : ∀ y k,update t (riseRest σ m) y (riseSlots σ k)=t (riseSlots σ k) :=
        fun y k => update_of_ne (rest_ne_slots σ m k).symm _ _
      have hr : ∀ y,(fun m' => update t (riseRest σ m) y (riseRest σ m'))=update (fun m' => t (riseRest σ m')) m y :=
        fun y => (update_comp_eq_of_injective t (riseRest_inj σ) m y)
      simp only [riseTen,WithLp.ofLp_toLp,hk,hr]
      by_cases h3 : ∀ k : Fin 3,t (riseSlots σ k)=dd
      · simp only [if_pos h3,if_pos (And.intro h3 h1.2)]; rfl
      · simp only [if_neg h3,mul_zero,sum_const_zero]
        rw [if_neg (fun h => h3 h.1)]
    · rw [if_neg h1,if_neg (fun h => h1 ⟨h.1 k1,h.2⟩)]
  have hR : ∀ b : Fin (d+1) → J,qReadFun (prevOne m) (prevOne_inj m) dd cp i (WithLp.toLp 2 a : Ten J (d+1)) b=
      if b 0=dd ∧ b m.succ=dd then G (fun m' => b m'.succ) else 0 := by
    intro b
    rw [qReadFun_two]
    have e0 : prevOne m 0=0 := rfl
    have e1 : prevOne m 1=m.succ := rfl
    simp only [e0,e1,hcp0,hcp1,mul_assoc,← Finset.mul_sum,sum_single_mul]
    split_ifs
    · refine sum_congr rfl fun y _ => ?_
      congr 2
      funext x
      refine Fin.cases ?_ (fun m' => ?_) x
      · simp [slotCons,update_of_ne (Fin.succ_ne_zero m).symm]
      · simp only [slotCons,Fin.cons_succ]
        by_cases hm : m'=m
        · subst hm; simp
        · rw [update_of_ne (fun e => hm (Fin.succ_injective _ e)),update_of_ne (Fin.succ_ne_zero m'),
            update_of_ne hm]
    · rfl
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs,sq_abs,qReadM_apply,hL,hR]
  rw [← (slotPerm σ.symm).sum_comp,slot_triple_sum,slot_sum_head]
  have hp : ∀ (u : Fin d → J) (x y w : J) (k : Fin 3),
      slotPerm σ.symm (slotCons x (slotCons y (slotCons w u))) (riseSlots σ k)=
        slotCons x (slotCons y (slotCons w u)) ⟨k,by omega⟩ := by
    intro u x y w k
    simp [slotPerm,riseSlots]
  have hq : ∀ (u : Fin d → J) (x y w : J) (m : Fin d),
      slotPerm σ.symm (slotCons x (slotCons y (slotCons w u))) (riseRest σ m)=u m := by
    intro u x y w m
    simp only [slotPerm,riseRest,Equiv.coe_fn_mk,comp_apply,Equiv.symm_apply_apply]
    exact cons3_apply x y w u m
  have cond : ∀ (u : Fin d → J) (x y w : J),(∀ k : Fin 3,slotCons x (slotCons y (slotCons w u)) ⟨k,by omega⟩=dd) ↔
      (x=dd ∧ y=dd ∧ w=dd) := by
    intro u x y w
    constructor
    · intro h; exact ⟨h 0,h 1,h 2⟩
    · rintro ⟨rfl,rfl,rfl⟩ k; fin_cases k <;> rfl
  simp only [hp,hq,cond]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  have hu' : ∀ x : J,(fun m' : Fin d => (slotCons x u : Fin (d+1) → J) m'.succ)=u := by
    intro x; funext m'; simp [slotCons]
  have hs : ∀ x : J,(slotCons x u : Fin (d+1) → J) m.succ=u m := by intro x; simp [slotCons]
  simp only [slot_head_cons,hu',hs,ite_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,and_assoc]
  simp only [ite_and,Finset.sum_ite_eq',Finset.mem_univ,if_true]

end

end SlabHeat3D

namespace SlabHeat3D
open Matrix Finset Function FiniteMin Tensor
open scoped BigOperators Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

/-- The `(position,position)` part of the offset norm. -/
theorem offNorm_ff (Km : Matrix J J ℝ) :
    ∑ z : Off n M,univ.sup' univ_nonempty (fun x : I => offEntry Km false false x z) ≤ offNorm Km := by
  unfold offNorm
  have hnn : ∀ σ σ' : Bool,0 ≤ ∑ z : Off n M,univ.sup' univ_nonempty (fun x : I => offEntry Km σ σ' x z) :=
    fun σ σ' => sum_nonneg fun z _ => (offEntry_nonneg Km σ σ' (Classical.arbitrary I) z).trans
      (le_sup' (fun x : I => offEntry Km σ σ' x z) (mem_univ _))
  refine le_trans ?_ (single_le_sum (f:=fun σ : Bool => ∑ σ' : Bool,∑ z : Off n M,
    univ.sup' univ_nonempty (fun x : I => offEntry Km σ σ' x z)) (fun σ _ => sum_nonneg fun σ' _ => hnn σ σ')
    (mem_univ false))
  exact single_le_sum (f:=fun σ' : Bool => ∑ z : Off n M,univ.sup' univ_nonempty (fun x : I => offEntry Km false σ' x z))
    (fun σ' _ => hnn false σ') (mem_univ false)

theorem offEntry_ff (Km : Matrix J J ℝ) (x : I) (z : Off n M) (h : OffOk x z) :
    |Km (.inl x) (.inl (offTarget x z h))| ≤ univ.sup' univ_nonempty (fun x : I => offEntry Km false false x z) := by
  refine le_trans (le_of_eq ?_) (le_sup' (fun x : I => offEntry Km false false x z) (mem_univ x))
  unfold offEntry
  split_ifs with h'
  · rfl
  · exact absurd h h'

/-- **One marked slot is new, summed over the offsets of the base site.** The coefficient of the
base site `l` at the reading site `i` is the entry `K_{il}` of a matrix, the two unread new legs
have bounded length, and at every offset `z` the readings of `w_{i+z}` (unit column at the new
slot) are at most `R`: then `‖D_sX‖≤‖K‖_off·√(L₁L₂)·R`. -/
theorem one_old_off {j : ℕ} (s : Fin 2 → Fin j) (hs : Injective s) (dd : J) {u0 u1 : Fin j}
    (hu0 : u0 ∉ Set.range s) (hu1 : u1 ∉ Set.range s) (c : Fin 2 → I → J → ℝ) (e0 e1 e2 : I → J → ℝ)
    (w : I → Ten J j) (Km : Matrix J J ℝ) (hk : ∀ i l,e0 l ⬝ᵥ c 0 i=Km (.inl i) (.inl l)) {L1 L2 R : ℝ}
    (hL1 : ∀ l,e1 l ⬝ᵥ e1 l ≤ L1) (hL2 : ∀ l,e2 l ⬝ᵥ e2 l ≤ L2) (hR0 : 0 ≤ R)
    (hR : ∀ z : Off n M,∑ i,(if h : OffOk i z then
      ‖qReadM s hs dd (setColM c 0 fun _ => (Pi.single dd 1 : J → ℝ)) i (w (offTarget i z h))‖^2 else 0) ≤ R^2) :
    ‖readML s hs c (∑ l,legOp (colMat dd (e0 l)) (s 0) (legOp (colMat dd (e1 l)) u0
        (legOp (colMat dd (e2 l)) u1 (w l))))‖ ≤ offNorm Km*Real.sqrt (L1*L2)*R := by
  have hL1' : 0 ≤ L1 := (dotProduct_self_star_nonneg _).trans (hL1 (Classical.arbitrary I)) |>.trans' le_rfl
  have hL2' : 0 ≤ L2 := (dotProduct_self_star_nonneg _).trans (hL2 (Classical.arbitrary I)) |>.trans' le_rfl
  set c'' := setColM c 0 fun _ => (Pi.single dd 1 : J → ℝ)
  set S : I → Ten J j →L[ℝ] Ten J j := fun l => (legOp (colMat dd (e1 l)) u0).comp (legOp (colMat dd (e2 l)) u1)
  set sz : Off n M → ℝ := fun z => univ.sup' univ_nonempty (fun x : I => offEntry Km false false x z)
  set V : Off n M → EuclideanSpace ℝ (I × (RestM s → J)) := fun z => WithLp.toLp 2 fun q =>
    if h : OffOk q.1 z then Km (.inl q.1) (.inl (offTarget q.1 z h))*readM s hs c'' (S (offTarget q.1 z h) (w (offTarget q.1 z h))) q else 0
  have hX : readML s hs c (∑ l,legOp (colMat dd (e0 l)) (s 0) (legOp (colMat dd (e1 l)) u0
      (legOp (colMat dd (e2 l)) u1 (w l))))=∑ z,V z := by
    refine PiLp.ext fun q => ?_
    obtain ⟨i,ρ⟩ := q
    rw [readML_apply,readM_sum]
    simp only [readM_insert s hs c dd _ 0 _ i ρ,hk]
    rw [sum_off i]
    simp only [V,WithLp.ofLp_sum,Finset.sum_apply]
    refine sum_congr rfl fun z _ => ?_
    split_ifs <;> rfl
  have hV : ∀ z,‖V z‖ ≤ sz z*Real.sqrt (L1*L2)*R := by
    intro z
    have hsz : 0 ≤ sz z := (offEntry_nonneg Km false false (Classical.arbitrary I) z).trans
      (le_sup' (fun x : I => offEntry Km false false x z) (mem_univ _))
    rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero,EuclideanSpace.norm_sq_eq,
      Fintype.sum_prod_type]
    have step : ∀ i,(∑ ρ,‖(V z).ofLp (i,ρ)‖^2) ≤ (sz z)^2*(L1*L2)*(if h : OffOk i z then
        ‖qReadM s hs dd c'' i (w (offTarget i z h))‖^2 else 0) := by
      intro i
      by_cases h : OffOk i z
      · have e : ∑ ρ,‖(V z).ofLp (i,ρ)‖^2=Km (.inl i) (.inl (offTarget i z h))^2*
            ∑ ρ,readM s hs c'' (S (offTarget i z h) (w (offTarget i z h))) (i,ρ)^2 := by
          rw [mul_sum]; refine sum_congr rfl fun ρ _ => ?_
          simp only [V,dif_pos h,Real.norm_eq_abs,sq_abs,mul_pow]
        rw [e,← norm_qReadM_sq s hs dd c'' i]
        have hS : qReadM s hs dd c'' i (S (offTarget i z h) (w (offTarget i z h)))=
            S (offTarget i z h) (qReadM s hs dd c'' i (w (offTarget i z h))) := by
          simp only [S,ContinuousLinearMap.comp_apply]
          rw [qReadM_legOp_rest s hs dd c'' i _ hu0,qReadM_legOp_rest s hs dd c'' i _ hu1]
        rw [hS]
        have hn : ‖S (offTarget i z h) (qReadM s hs dd c'' i (w (offTarget i z h)))‖^2 ≤
            (L1*L2)*‖qReadM s hs dd c'' i (w (offTarget i z h))‖^2 := by
          simp only [S,ContinuousLinearMap.comp_apply]
          refine (norm_insert_le dd (e1 _) u0 _).trans ?_
          refine (mul_le_mul (hL1 _) (norm_insert_le dd (e2 _) u1 _) (sq_nonneg _) hL1').trans ?_
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hL2 _) hL1') (sq_nonneg _)
        have hk2 : Km (.inl i) (.inl (offTarget i z h))^2 ≤ (sz z)^2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (offEntry_ff Km i z h) 2
        rw [dif_pos h,mul_assoc]
        exact mul_le_mul hk2 hn (sq_nonneg _) (sq_nonneg _)
      · simp [V,dif_neg h]
    refine (sum_le_sum fun i _ => step i).trans ?_
    rw [← mul_sum,mul_pow,mul_pow,Real.sq_sqrt (mul_nonneg hL1' hL2')]
    exact mul_le_mul_of_nonneg_left (hR z) (by positivity)
  rw [hX]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun z _ => hV z).trans ?_)
  rw [← sum_mul,← sum_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (offNorm_ff Km) (Real.sqrt_nonneg _)) hR0

end

end SlabHeat3D
