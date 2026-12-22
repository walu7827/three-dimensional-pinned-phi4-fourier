import SlabHeat3D.M4GrV
import SlabHeat3D.ExcludedDriftLeg

/-!
# M4: the le:graded diagonal action on the M4 tensors

propagator.tex, le:graded: `𝖢_j=∑_r(C^T)_r` and `𝖣_{rl}` acts on legs `r,l`
by `∑_i(a_i⊗a_i)(a_i⊗a_i)^T`. The Gibbs Gram and diagonal estimates
(`DiagonalGradeEstimate`, `diagonalDriftApprox`) are written with
`driftLeg` and `twoLegAction` on complex slot functions; the growing-degree
test uses `legOp` and `pairD` on `Ten J j`. On real tensors they agree:

* `driftLeg_ten` — `driftLeg W h K=(C^T)_hK`, `C=energyDriftMatrix W`;
* `twoLeg_ten` — `twoLegAction B s K=𝖣_{p₀p₁}K` with `a_i=energyPositionRow B i`,
  `p₀<p₁` the two legs of `s`.
-/

namespace SlabHeat3D
open Finset Function Matrix Tensor
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M] {k : ℕ}
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)

/-- A real tensor as a complex slot function. -/
def cTen {j : ℕ} (K : Ten J j) : (Fin j → J) → ℂ := fun a => (K.ofLp a:ℂ)

/-- The two chosen legs of a leg pair, in increasing order. -/
def legOfPair {j : ℕ} (s : LegPair j) (i : Fin 2) : Fin j := s.val.orderEmbOfFin (leg_pair_card s) i

theorem legOfPair_ne {j : ℕ} (s : LegPair j) : legOfPair s 0 ≠ legOfPair s 1 := fun h =>
  absurd ((s.val.orderEmbOfFin (leg_pair_card s)).injective h) (by decide)

theorem fill_update_pair {j : ℕ} {X : Type*} (s : LegPair j) (b : Fin 2 → X) (a : Fin j → X) :
    fillLegs s b (a ∘ restLegs s)=update (update a (legOfPair s 0) (b 0)) (legOfPair s 1) (b 1) := by
  funext x
  by_cases hx : x ∈ s.val
  · have hr : x ∈ Set.range (s.val.orderEmbOfFin (leg_pair_card s)) := by
      rw [Finset.range_orderEmbOfFin]; exact hx
    obtain ⟨i,rfl⟩ := hr
    rw [fill_chosen]
    fin_cases i
    · change b 0=update (update a (legOfPair s 0) (b 0)) (legOfPair s 1) (b 1) (legOfPair s 0)
      rw [update_of_ne (legOfPair_ne s),update_self]
    · change b 1=update (update a (legOfPair s 0) (b 0)) (legOfPair s 1) (b 1) (legOfPair s 1)
      rw [update_self]
  · have hc : x ∈ univ.map (restLegs s) := by rw [rest_legs_map]; exact mem_compl.mpr hx
    obtain ⟨y,-,rfl⟩ := mem_map.mp hc
    have h0 : restLegs s y ≠ legOfPair s 0 := fun e => hx (e ▸ Finset.orderEmbOfFin_mem _ _ _)
    have h1 : restLegs s y ≠ legOfPair s 1 := fun e => hx (e ▸ Finset.orderEmbOfFin_mem _ _ _)
    rw [update_of_ne h1,update_of_ne h0]
    exact congrFun (fill_rest s b (a ∘ restLegs s)) y

theorem legOfPair_lt {j : ℕ} (s : LegPair j) : legOfPair s 0<legOfPair s 1 :=
  (s.val.orderEmbOfFin (leg_pair_card s)).strictMono (by decide)

theorem legPair_ext {j : ℕ} {s t : LegPair j} (h0 : legOfPair s 0=legOfPair t 0) (h1 : legOfPair s 1=legOfPair t 1) :
    s=t := by
  have hf : (s.val.orderEmbOfFin (leg_pair_card s) : Fin 2 → Fin j)=t.val.orderEmbOfFin (leg_pair_card t) := by
    funext i; fin_cases i
    · exact h0
    · exact h1
  have hs := Finset.range_orderEmbOfFin s.val (leg_pair_card s)
  have ht := Finset.range_orderEmbOfFin t.val (leg_pair_card t)
  rw [hf,ht] at hs
  exact Subtype.ext (Finset.coe_injective hs.symm)

/-- **Leg pairs are the ordered pairs `a<b`.** -/
theorem sum_legPair {j : ℕ} {β : Type*} [AddCommMonoid β] (f : Fin j → Fin j → β) :
    ∑ s : LegPair j,f (legOfPair s 0) (legOfPair s 1)=∑ p ∈ pairs j,f p.1 p.2 := by
  refine Finset.sum_bij (fun s _ => (legOfPair s 0,legOfPair s 1)) (fun s _ => mem_filter.mpr ⟨mem_univ _,legOfPair_lt s⟩)
    (fun s _ t _ e => legPair_ext (congrArg Prod.fst e) (congrArg Prod.snd e)) (fun p hp => ?_) (fun _ _ => rfl)
  have hlt := (mem_filter.mp hp).2
  let s : LegPair j := ⟨{p.1,p.2},mem_powersetCard.mpr ⟨subset_univ _,card_pair (ne_of_lt hlt)⟩⟩
  have hm : StrictMono (![p.1,p.2] : Fin 2 → Fin j) := by
    refine Fin.strictMono_iff_lt_succ.mpr fun i => ?_
    fin_cases i; exact hlt
  have hu := Finset.orderEmbOfFin_unique (s:={p.1,p.2}) (leg_pair_card s)
    (f:=![p.1,p.2]) (fun i => by fin_cases i <;> simp) hm
  refine ⟨s,mem_univ _,?_⟩
  have e0 : legOfPair s 0=p.1 := (congrFun hu 0).symm
  have e1 : legOfPair s 1=p.2 := (congrFun hu 1).symm
  show (legOfPair s 0,legOfPair s 1)=p
  rw [e0,e1]

theorem chart_row (B : Matrix I I ℝ) (i : I) (c : J) : chartEntry B (.inl i) c=energyPositionRow B i c := by
  cases c <;> rfl

/-- **`driftLeg` is the one-leg operator of `C^T`.** -/
theorem driftLeg_ten (W : Matrix I I ℝ) (h : Fin (k+1)) (K : Ten J (k+1)) (a : Fin (k+1) → J) :
    driftLeg W h (cTen K) a=((legOp (energyDriftMatrix W)ᵀ h K).ofLp a:ℂ) := by
  simp only [driftLeg,cTen,legOp_apply,transpose_apply]
  push_cast; rfl

/-- **`twoLegAction` is `𝖣_{p₀p₁}`.** -/
theorem twoLeg_ten (B : Matrix I I ℝ) (s : LegPair (k+1)) (K : Ten J (k+1)) (a : Fin (k+1) → J) :
    twoLegAction B s (cTen K) a=
      ((pairD (fun i => energyPositionRow B i) (legOfPair s 0) (legOfPair s 1) K).ofLp a:ℂ) := by
  have hne := legOfPair_ne s
  simp only [twoLegAction,twoLegKernel,cTen,fill_update_pair]
  simp only [pairD,ContinuousLinearMap.sum_apply,ContinuousLinearMap.comp_apply,WithLp.ofLp_sum,
    Finset.sum_apply,legOp_apply]
  push_cast
  rw [← (finTwoArrowEquiv J).symm.sum_comp,Fintype.sum_prod_type]
  simp only [finTwoArrowEquiv_symm_apply,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one]
  simp_rw [update_of_ne hne.symm,chart_row,qm,Finset.sum_mul,Finset.mul_sum]
  conv_lhs => enter [2,x]; rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  simp only [legOfPair]
  push_cast
  ring

/-- `∑_{a<b}𝖣_{ab}∑_{l∉\{a,b\}}(C^T)_l=∑_l(C^T)_l∑_{a<b,\,l∉\{a,b\}}𝖣_{ab}`. -/
theorem pair_drift_swap {X : Type*} [Fintype X] [DecidableEq X] {ι : Type*} [Fintype ι] {j : ℕ}
    (a : ι → X → ℝ) (A : Matrix X X ℝ) (K : Ten X j) :
    ∑ p ∈ pairs j,pairD a p.1 p.2 (∑ h ∈ univ.filter (fun h => h ≠ p.1 ∧ h ≠ p.2),legOp A h K)=
      ∑ l,legOp A l (∑ p ∈ pairsOff j l,pairD a p.1 p.2 K) := by
  simp only [map_sum]
  have e : ∀ p ∈ pairs j,∀ h ∈ univ.filter (fun h : Fin j => h ≠ p.1 ∧ h ≠ p.2),
      pairD a p.1 p.2 (legOp A h K)=legOp A h (pairD a p.1 p.2 K) := fun p _ h hh =>
    pairD_comm_leg a A (mem_filter.mp hh).2.1.symm (mem_filter.mp hh).2.2.symm K
  rw [sum_congr rfl fun p hp => sum_congr rfl (e p hp)]
  refine Finset.sum_comm' fun p h => ?_
  simp only [pairsOff,mem_filter,mem_univ,true_and]
  tauto

/-- **The first-order diagonal on real tensors**:
`∑_h(C^T)_hK-3ε∑_{a<b}𝖣_{ab}∑_{h∉\{a,b\}}(C^T)_hK=M𝖡_jK+3ε²(∑𝖣)𝖯_jK`. -/
theorem diag_real {X : Type*} [Fintype X] [DecidableEq X] {ι : Type*} [Fintype ι] {j : ℕ}
    (a : ι → X → ℝ) (A : Matrix X X ℝ) (ε : ℝ) (K : Ten X j) :
    ∑ h,legOp A h K-(3*ε) • ∑ p ∈ pairs j,pairD a p.1 p.2
        (∑ h ∈ univ.filter (fun h => h ≠ p.1 ∧ h ≠ p.2),legOp A h K)=
      mOp a ε (bOp a A ε K)+(3*ε^2) • dSum a (pOp a A K) := by
  rw [mB_eq,pair_drift_swap,sub_add_cancel]
  simp only [xOp,ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.sum_apply,map_sub,map_smul,sum_sub_distrib,← smul_sum]

theorem cTen_sum {j : ℕ} {ι : Type*} (S : Finset ι) (f : ι → Ten J j) (a : Fin j → J) :
    cTen (∑ x ∈ S,f x) a=∑ x ∈ S,cTen (f x) a := by
  simp only [cTen,WithLp.ofLp_sum,Finset.sum_apply]; push_cast; rfl

theorem not_mem_pair {j : ℕ} (s : LegPair j) (h : Fin j) : h ∉ s.val ↔ h ≠ legOfPair s 0 ∧ h ≠ legOfPair s 1 := by
  have hr := Finset.range_orderEmbOfFin s.val (leg_pair_card s)
  constructor
  · intro hh
    exact ⟨fun e => hh (e ▸ Finset.orderEmbOfFin_mem _ _ _),fun e => hh (e ▸ Finset.orderEmbOfFin_mem _ _ _)⟩
  · rintro ⟨h0,h1⟩ hh
    have : h ∈ Set.range (s.val.orderEmbOfFin (leg_pair_card s)) := by rw [hr]; exact hh
    obtain ⟨i,rfl⟩ := this
    fin_cases i
    · exact h0 rfl
    · exact h1 rfl

/-- **le:graded's first-order diagonal is `M𝖡_j+3ε²(∑𝖣)𝖯_j` on real tensors.** -/
theorem diagonalDriftApprox_ten (W Bm : Matrix I I ℝ) (ε : ℝ) (K : Ten J (k+1)) (a : Fin (k+1) → J) :
    diagonalDriftApprox W Bm ε (cTen K) a=
      cTen (mOp (fun i => energyPositionRow Bm i) ε (bOp (fun i => energyPositionRow Bm i) (energyDriftMatrix W)ᵀ ε K)+
        (3*ε^2) • dSum (fun i => energyPositionRow Bm i) (pOp (fun i => energyPositionRow Bm i) (energyDriftMatrix W)ᵀ K)) a := by
  rw [← diag_real]
  have inner : ∀ s : LegPair (k+1),(fun t => ∑ h : Fin (k+1) with h ∉ s.val,driftLeg W h (cTen K) t)=
      cTen (∑ h ∈ univ.filter (fun h => h ≠ legOfPair s 0 ∧ h ≠ legOfPair s 1),legOp (energyDriftMatrix W)ᵀ h K) := by
    intro s; funext t
    rw [cTen_sum]
    simp_rw [driftLeg_ten]
    refine sum_congr ?_ fun _ _ => rfl
    ext h; simp only [mem_filter,mem_univ,true_and,not_mem_pair]
  have tw : ∀ s : LegPair (k+1),twoLegAction Bm s (fun t => ∑ h : Fin (k+1) with h ∉ s.val,driftLeg W h (cTen K) t) a=
      ((pairD (fun i => energyPositionRow Bm i) (legOfPair s 0) (legOfPair s 1)
        (∑ h ∈ univ.filter (fun h => h ≠ legOfPair s 0 ∧ h ≠ legOfPair s 1),legOp (energyDriftMatrix W)ᵀ h K)).ofLp a:ℂ) := by
    intro s; rw [inner s,twoLeg_ten]
  unfold diagonalDriftApprox
  rw [Finset.sum_congr rfl fun s _ => tw s]
  simp only [driftLeg_ten]
  rw [sum_legPair (fun r l => ((pairD (fun i => energyPositionRow Bm i) r l
    (∑ h ∈ univ.filter (fun h => h ≠ r ∧ h ≠ l),legOp (energyDriftMatrix W)ᵀ h K)).ofLp a:ℂ))]
  simp only [cTen,WithLp.ofLp_sub,WithLp.ofLp_smul,WithLp.ofLp_sum,Pi.sub_apply,Pi.smul_apply,Finset.sum_apply,
    smul_eq_mul]
  push_cast; ring

end

end SlabHeat3D
