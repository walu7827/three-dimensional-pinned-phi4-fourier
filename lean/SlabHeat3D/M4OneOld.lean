import SlabHeat3D.M4TwoOld
import SlabHeat3D.M4TwoNewSlab
import SlabHeat3D.M4OldDesc

/-!
# M4: a new and an old leg read together (le:gr-identities, a descent with one old leg)

growing.tex, proof of le:gr-identities: "When one new and one old leg are read and `i>0`, reading
the rise leg and the old leg at the previous level gains `n^{-1/2}` (Lemma le:twoleg)."

A new slot of `riseTen a σ l` carries the reference label; read there by the unit column and at
an old slot by `c₁`, it is the reading of `a` at its rise slot `0` by the momentum unit column of
`l` and at the corresponding old slot by `c₁` (`norm_qReadM_newOld`).
-/

namespace SlabHeat3D.Tensor
open Function Finset FiniteMin
open scoped Matrix

variable {J : Type*} [Fintype J] [DecidableEq J] {j : ℕ}

theorem splitM_symm_two (s : Fin 2 → Fin j) (hs : Injective s) (t : Fin j → J) (y0 y1 : J) :
    (splitM s hs).symm (![y0,y1],(splitM s hs t).2)=update (update t (s 0) y0) (s 1) y1 := by
  have h01 : s 0 ≠ s 1 := hs.ne (by decide)
  funext r
  by_cases hr : r ∈ Set.range s
  · obtain ⟨k,rfl⟩ := hr
    rw [splitM_symm_slot]
    fin_cases k
    · simp [update_of_ne h01]
    · simp
  · have hr0 : r ≠ s 0 := fun e => hr ⟨0,e.symm⟩
    have hr1 : r ≠ s 1 := fun e => hr ⟨1,e.symm⟩
    rw [splitM_symm_rest s hs _ _ ⟨r,hr⟩,splitM_snd,update_of_ne hr1,update_of_ne hr0]

theorem sum_fin_two_fun (f : (Fin 2 → J) → ℝ) : ∑ y,f y=∑ y0,∑ y1,f ![y0,y1] := by
  rw [← (piFinTwoEquiv (fun _ => J)).symm.sum_comp,Fintype.sum_prod_type]
  refine sum_congr rfl fun y0 _ => sum_congr rfl fun y1 _ => ?_
  congr 1

/-- **A two-slot reading whose first column is a unit vector.** -/
theorem norm_qReadM_unit {ι : Type*} (s : Fin 2 → Fin j) (hs : Injective s) (d e : J) (c : Fin 2 → ι → J → ℝ)
    (i : ι) (hc : c 0 i=Pi.single e 1) (K : Ten J j) :
    ‖qReadM s hs d c i K‖^2=∑ t : Fin j → J,
      if t (s 0)=d ∧ t (s 1)=d then (∑ y,c 1 i y*K.ofLp (update (update t (s 0) e) (s 1) y))^2 else 0 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine sum_congr rfl fun t _ => ?_
  rw [Real.norm_eq_abs,sq_abs,qReadM_apply,qReadFun]
  have hcond : (splitM s hs t).1=(fun _ => d) ↔ t (s 0)=d ∧ t (s 1)=d := by
    constructor
    · intro h; exact ⟨by rw [← splitM_fst s hs t 0,h],by rw [← splitM_fst s hs t 1,h]⟩
    · rintro ⟨h0,h1⟩; funext k; fin_cases k
      · rw [splitM_fst]; exact h0
      · rw [splitM_fst]; exact h1
  by_cases h : t (s 0)=d ∧ t (s 1)=d
  · rw [if_pos (hcond.mpr h),if_pos h]
    congr 1
    rw [readM,sum_fin_two_fun]
    simp only [Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,hc]
    rw [sum_eq_single e]
    · refine sum_congr rfl fun y _ => ?_
      rw [splitM_symm_two]; simp
    · intro b _ hb; simp [hb]
    · simp
  · rw [if_neg (fun h' => h (hcond.mp h')),if_neg h]; simp

end SlabHeat3D.Tensor

namespace SlabHeat3D.FiniteMin
open Finset

/-- A sum over the second label, regrouped by the offsets `φ δ` that cover each pair once. -/
theorem sum_cover {ι Λ Δ : Type*} [Fintype Λ] [Fintype Δ] [DecidableEq Λ] (φ : Δ → ι → Option Λ)
    (hφ : ∀ i l,∃! δ,φ δ i=some l) (i : ι) (F : Λ → ℝ) :
    ∑ l,F l=∑ δ,(φ δ i).elim 0 F := by
  classical
  have e : ∀ δ,(φ δ i).elim 0 F=∑ l,if φ δ i=some l then F l else 0 := by
    intro δ
    cases h : φ δ i with
    | none => simp
    | some l => simp [Option.elim]
  simp only [e]
  rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  obtain ⟨δ,hδ,hu⟩ := hφ i l
  rw [sum_eq_single δ]
  · simp [hδ]
  · intro b _ hb; rw [if_neg (fun h => hb (hu b h))]
  · simp

/-- **Minkowski over the offsets.** -/
theorem offset_minkowski {ι Δ : Type*} [Fintype ι] [Fintype Δ] (A : ι → ℝ) (b : Δ → ι → ℝ)
    (hA0 : ∀ i,0 ≤ A i) (hA : ∀ i,A i ≤ ∑ δ,b δ i) (hb : ∀ δ i,0 ≤ b δ i) :
    √(∑ i,A i^2) ≤ ∑ δ,√(∑ i,b δ i^2) := by
  have e : ∀ f : ι → ℝ,√(∑ i,f i^2)=‖(WithLp.toLp 2 f : EuclideanSpace ℝ ι)‖ := by
    intro f; rw [EuclideanSpace.norm_eq]; simp [sq_abs]
  have h1 : √(∑ i,A i^2) ≤ √(∑ i,(∑ δ,b δ i)^2) :=
    Real.sqrt_le_sqrt (sum_le_sum fun i _ => pow_le_pow_left₀ (hA0 i) (hA i) 2)
  refine h1.trans ?_
  rw [e (fun i => ∑ δ,b δ i),sum_congr rfl fun δ _ => e (b δ)]
  have : (WithLp.toLp 2 (fun i => ∑ δ,b δ i) : EuclideanSpace ℝ ι)=∑ δ,WithLp.toLp 2 (b δ) := by
    ext i; simp
  rw [this]
  exact norm_sum_le _ _

end SlabHeat3D.FiniteMin

namespace SlabHeat3D
open Function Finset Tensor
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {I : Type*} [Fintype I] [DecidableEq I] {d : ℕ}
local notation "J" => SlabCoord I

variable (σ : Equiv.Perm (Fin (d+3)))

/-- Sums over the labels with the new slots at the reference label. -/
theorem sum_rise_split (dd : J) (G : (Fin d → J) → ℝ) :
    ∑ t : Fin (d+3) → J,(if ∀ k,t (riseSlots σ k)=dd then G (t ∘ riseRest σ) else 0)=∑ u,G u := by
  rw [← (slotPerm σ.symm).sum_comp,slot_triple_sum]
  have hp : ∀ (u : Fin d → J) (x y w : J) (k : Fin 3),
      slotPerm σ.symm (slotCons x (slotCons y (slotCons w u))) (riseSlots σ k)=
        slotCons x (slotCons y (slotCons w u)) ⟨k,by omega⟩ := by
    intro u x y w k
    simp [slotPerm,riseSlots]
  have hq : ∀ (u : Fin d → J) (x y w : J),
      slotPerm σ.symm (slotCons x (slotCons y (slotCons w u))) ∘ riseRest σ=u := by
    intro u x y w; funext m
    simp only [slotPerm,riseRest,Equiv.coe_fn_mk,comp_apply,Equiv.symm_apply_apply]
    exact cons3_apply x y w u m
  refine sum_congr rfl fun u _ => ?_
  have cond : ∀ x y w : J,(∀ k : Fin 3,slotCons x (slotCons y (slotCons w u)) ⟨k,by omega⟩=dd) ↔
      (x=dd ∧ y=dd ∧ w=dd) := by
    intro x y w
    constructor
    · intro h; exact ⟨h 0,h 1,h 2⟩
    · rintro ⟨rfl,rfl,rfl⟩ k; fin_cases k <;> rfl
  simp only [hp,hq,cond,ite_and]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true]

/-- The new slot and the old slot `riseRest σ m₀`. -/
def newOld (k1 : Fin 3) (m0 : Fin d) : Fin 2 → Fin (d+3) := ![riseSlots σ k1,riseRest σ m0]

theorem newOld_inj (k1 : Fin 3) (m0 : Fin d) : Injective (newOld σ k1 m0) := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp_all [newOld]
  · exact absurd h.symm (rest_ne_slots σ m0 k1)
  · exact absurd h (rest_ne_slots σ m0 k1)

/-- The rise slot and the old slot `m₀+1` of the previous tensor. -/
def riseOld (m0 : Fin d) : Fin 2 → Fin (d+1) := ![0,m0.succ]

theorem riseOld_inj (m0 : Fin d) : Injective (riseOld (d:=d) m0) := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp_all [riseOld]
  · exact absurd h.symm (Fin.succ_ne_zero m0)

/-- **A new and an old slot of `riseTen a σ l`** are the rise slot of `a`, read by the momentum
unit column of `l`, and the old slot. -/
theorem norm_qReadM_newOld {ι : Type*} (a : SlotArray J (d+1)) (dd : J) (k1 : Fin 3) (m0 : Fin d)
    (c c' : Fin 2 → ι → J → ℝ) (i : ι) (l : I) (hc0 : c 0 i=Pi.single dd 1)
    (hc'0 : c' 0 i=Pi.single (.inr l) 1) (hc1 : c' 1 i=c 1 i) :
    ‖qReadM (newOld σ k1 m0) (newOld_inj σ k1 m0) dd c i (riseTen a σ dd l)‖=
      ‖qReadM (riseOld m0) (riseOld_inj m0) dd c' i (WithLp.toLp 2 a)‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),norm_qReadM_unit _ _ dd dd c i hc0,
    norm_qReadM_unit _ _ dd (.inr l) c' i hc'0]
  set G : (Fin d → J) → ℝ := fun u =>
    if u m0=dd then (∑ y,c 1 i y*a (slotCons (.inr l) (update u m0 y)))^2 else 0
  have hrr : ∀ k,riseSlots σ k ≠ riseRest σ m0 := fun k e => rest_ne_slots σ m0 k e.symm
  have hrest : ∀ m,riseRest σ m ≠ riseSlots σ k1 := fun m => rest_ne_slots σ m k1
  have lhs : ∀ t : Fin (d+3) → J,
      (if t (newOld σ k1 m0 0)=dd ∧ t (newOld σ k1 m0 1)=dd then
        (∑ y,c 1 i y*(riseTen a σ dd l).ofLp (update (update t (newOld σ k1 m0 0) dd) (newOld σ k1 m0 1) y))^2
        else 0)=if ∀ k,t (riseSlots σ k)=dd then G (t ∘ riseRest σ) else 0 := by
    intro t
    simp only [newOld,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.head_cons]
    have hw : ∀ y,(∀ k,update (update t (riseSlots σ k1) dd) (riseRest σ m0) y (riseSlots σ k)=dd) ↔
        ∀ k,k ≠ k1 → t (riseSlots σ k)=dd := by
      intro y
      constructor
      · intro h k hk
        have := h k
        rwa [update_of_ne (hrr k),update_of_ne (riseSlots_ne σ hk)] at this
      · intro h k
        rw [update_of_ne (hrr k)]
        by_cases hk : k=k1
        · subst hk; simp
        · rw [update_of_ne (riseSlots_ne σ hk)]; exact h k hk
    have hu : ∀ y,(fun m => update (update t (riseSlots σ k1) dd) (riseRest σ m0) y (riseRest σ m))=
        update (t ∘ riseRest σ) m0 y := by
      intro y; funext m
      by_cases hm : m=m0
      · subst hm; simp
      · rw [update_of_ne ((riseRest_inj σ).ne hm),update_of_ne (hrest m),update_of_ne hm]; rfl
    simp only [riseTen,WithLp.ofLp_toLp,hw,hu]
    by_cases ht : ∀ k,t (riseSlots σ k)=dd
    · have h1 : t (riseSlots σ k1)=dd := ht k1
      have h2 : ∀ k,k ≠ k1 → t (riseSlots σ k)=dd := fun k _ => ht k
      simp only [h1,h2,implies_true,if_true,true_and,ht,G,comp_apply]
    · rw [if_neg ht]
      by_cases h1 : t (riseSlots σ k1)=dd
      · have h2 : ¬ ∀ k,k ≠ k1 → t (riseSlots σ k)=dd := by
          intro h; apply ht; intro k; by_cases hk : k=k1
          · subst hk; exact h1
          · exact h k hk
        simp [h2]
      · simp [h1]
  simp only [lhs]
  rw [sum_rise_split σ dd G,slot_sum_tail]
  refine sum_congr rfl fun u _ => ?_
  simp only [riseOld,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.head_cons,slot_head_cons]
  have hcons : ∀ x y,update (update (slotCons x u) 0 (.inr l)) m0.succ y=slotCons (.inr l) (update u m0 y) := by
    intro x y; funext r
    refine Fin.cases ?_ (fun m => ?_) r
    · rw [update_of_ne (Fin.succ_ne_zero m0).symm]; simp [slotCons]
    · by_cases hm : m=m0
      · subst hm; simp [slotCons]
      · rw [update_of_ne ((Fin.succ_injective _).ne hm),update_of_ne (Fin.succ_ne_zero m)]
        simp [slotCons,hm]
  have hs : ∀ x,slotCons x u m0.succ=u m0 := fun x => by simp [slotCons]
  simp only [hcons,hs,hc1,G,ite_and,Finset.sum_ite_eq',Finset.mem_univ,if_true]

end

end SlabHeat3D

namespace SlabHeat3D
open Matrix Finset Function FiniteMin Tensor Set
open scoped BigOperators Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
variable {ν ε : ℝ} (hν : 0<ν) (hε : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one hε hs
local notation "D" => energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs)

omit [NeZero M] in
theorem momentum_unit (B : Matrix I I ℝ) (l : I) : siteReadingRow B true l=Pi.single (.inr l) 1 := by
  funext y
  rcases y with y|y
  · simp [siteReadingRow,chartEntry,Pi.single_apply]
  · simp [siteReadingRow,chartEntry,Pi.single_apply,eq_comm]

theorem posRow_dot (i : I) : energyPositionRow (U)⁻¹ i ⬝ᵥ energyPositionRow (U)⁻¹ i ≤ physRowConst ν := by
  have := posRow_length hν hε hs i
  simpa [dotProduct,sq] using this

/-- **A new and an old leg read together** (one insertion of the rise, before propagation): the
new slot meets the insertion through `k_{il}=b_l·c₀(i)`, the two other inserted legs are bounded,
and grouping the input sites by the offsets `φ δ` the reading is that of the previous tensor at
its rise slot (momentum column of `φ δ i`) and the old slot. -/
theorem newOld_read {d : ℕ} (σ : Equiv.Perm (Fin (d+3))) (k1 : Fin 3) (m0 : Fin d) (dd : J)
    (h : Fin 2 → ℝ) (p : Fin 2 → Bool) (τm : Fin 2 → I → Option I) (x : Ten J (d+1))
    {Δ : Type*} [Fintype Δ] (φ : Δ → I → Option I) (hφ : ∀ i l,∃! δ,φ δ i=some l) (W : Δ → ℝ)
    (hW0 : ∀ δ,0 ≤ W δ)
    (hW : ∀ δ i l,φ δ i=some l → |energyPositionRow (U)⁻¹ l ⬝ᵥ rdCol hν hε hs h p τm 0 i| ≤ W δ) :
    ‖readML (newOld σ k1 m0) (newOld_inj σ k1 m0) (rdCol hν hε hs h p τm)
        (insJ (riseSlots σ) dd (fun _ l => energyPositionRow (U)⁻¹ l) (fun l => riseTenL σ dd l x))‖ ≤
      ∑ δ,W δ*physRowConst ν*‖readML (riseOld m0) (riseOld_inj m0)
        (rdCol hν hε hs ![0,h 1] ![true,p 1] ![φ δ,τm 1]) x‖ := by
  set s := newOld σ k1 m0
  have hs2 := newOld_inj σ k1 m0
  set sJ := riseSlots σ
  have hsJ : Injective sJ := riseSlots_inj σ
  set c := rdCol hν hε hs h p τm
  set e : I → J → ℝ := fun l => energyPositionRow (U)⁻¹ l
  set z : I → Ten J (d+3) := fun l => riseTenL σ dd l x
  obtain ⟨k2,k3,hk⟩ := fin3_other k1
  set π := perm3 k1 k2 k3 hk
  rw [← insJ_perm sJ hsJ π,insJ_rev _ (perm_inj sJ hsJ π)]
  have e0 : (sJ ∘ π) 0=s 0 := by simp [π,s,newOld,sJ]
  rw [e0]
  have hu : ∀ k',k' ≠ k1 → sJ k' ∉ Set.range s := by
    rintro k' hk' ⟨k,hk''⟩
    fin_cases k
    · exact hk' (hsJ hk'').symm
    · exact rest_ne_slots σ m0 k' hk''
  have hu1 : (sJ ∘ π) 1 ∉ Set.range s := by simpa [π] using hu k2 hk.1.symm
  have hu2 : (sJ ∘ π) 2 ∉ Set.range s := by simpa [π] using hu k3 hk.2.1.symm
  set c'' := setColM c 0 fun _ => (Pi.single dd 1 : J → ℝ)
  set S : I → Ten J (d+3) →L[ℝ] Ten J (d+3) := fun l =>
    (legOp (colMat dd (e l)) ((sJ ∘ π) 1)).comp (legOp (colMat dd (e l)) ((sJ ∘ π) 2))
  have hP := physRowConst_nonneg ν
  have hasm := readM_assemble s hs2 dd c c'' _ (fun i l => e l ⬝ᵥ c 0 i) S z (fun l i K => by
      simp only [S,ContinuousLinearMap.comp_apply]
      rw [qReadM_legOp_rest s hs2 dd c'' i _ hu1,qReadM_legOp_rest s hs2 dd c'' i _ hu2])
    (fun i ρ => by
      rw [readM_sum]
      exact sum_congr rfl fun l _ => readM_insert s hs2 c dd (e l) 0 _ i ρ)
  have hS : ∀ l v,‖S l v‖ ≤ physRowConst ν*‖v‖ := by
    intro l v
    have h1 := norm_insert_le dd (e l) ((sJ ∘ π) 1) (legOp (colMat dd (e l)) ((sJ ∘ π) 2) v)
    have h2 := norm_insert_le dd (e l) ((sJ ∘ π) 2) v
    have hl := posRow_dot hν hε hs l
    have hsq : ‖S l v‖^2 ≤ (physRowConst ν*‖v‖)^2 := by
      simp only [S,ContinuousLinearMap.comp_apply]
      calc _ ≤ (e l ⬝ᵥ e l)*((e l ⬝ᵥ e l)*‖v‖^2) := h1.trans
              (mul_le_mul_of_nonneg_left h2 (dotProduct_self_star_nonneg _))
        _ ≤ physRowConst ν*(physRowConst ν*‖v‖^2) := by
              have := dotProduct_self_star_nonneg (e l)
              gcongr
        _ = _ := by ring
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by norm_num)).mp hsq
  have hm0 : ∀ v : J → ℝ,mflow (D) 0 v=v := fun v => by
    rw [show mflow (D) 0=ContinuousLinearMap.id ℝ _ by simp [mflow]; rfl]; rfl
  set g : Δ → I → ℝ := fun δ i => ‖qReadM (riseOld m0) (riseOld_inj m0) dd
    (rdCol hν hε hs ![0,h 1] ![true,p 1] ![φ δ,τm 1]) i x‖
  set f : I → I → Ten J (d+3) := fun l i => qReadM s hs2 dd c'' i (z l)
  have hfg : ∀ δ i l,φ δ i=some l → ‖f l i‖=g δ i := by
    intro δ i l hδ
    refine norm_qReadM_newOld σ x.ofLp dd k1 m0 c'' _ i l (by simp [c'',setColM]) ?_ ?_
    · simp only [rdCol,Matrix.cons_val_zero,hm0,offCol,hδ]
      exact momentum_unit _ l
    · simp [c'',setColM,rdCol,c]
  rw [← Real.sqrt_sq (norm_nonneg _),norm_readML_sq]
  rw [show (∑ l,legOp (colMat dd (e l)) (s 0) (legOp (colMat dd (e l)) ((sJ ∘ π) 1)
      (legOp (colMat dd (e l)) ((sJ ∘ π) 2) (z l))))=∑ l,legOp (colMat dd (e l)) (s 0) (S l (z l)) from rfl,hasm]
  have hmk := offset_minkowski (fun i => ‖∑ l,(e l ⬝ᵥ c 0 i) • S l (f l i)‖)
    (fun δ i => W δ*physRowConst ν*g δ i) (fun i => norm_nonneg _) (fun i => ?_)
    (fun δ i => by have := hW0 δ; positivity)
  · refine hmk.trans (le_of_eq (sum_congr rfl fun δ _ => ?_))
    rw [show (∑ i,(W δ*physRowConst ν*g δ i)^2)=(W δ*physRowConst ν)^2*∑ i,g δ i^2 by
      rw [mul_sum]; exact sum_congr rfl fun i _ => by ring,
      Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by have := hW0 δ; positivity)]
    congr 1
    rw [sum_norm_qReadM,Real.sqrt_sq (norm_nonneg _)]
  · calc ‖∑ l,(e l ⬝ᵥ c 0 i) • S l (f l i)‖ ≤ ∑ l,abs (e l ⬝ᵥ c 0 i)*(physRowConst ν*‖f l i‖) := by
          refine (norm_sum_le _ _).trans (sum_le_sum fun l _ => ?_)
          rw [norm_smul,Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hS l _) (abs_nonneg _)
      _ = ∑ δ,(φ δ i).elim 0 (fun l => abs (e l ⬝ᵥ c 0 i)*(physRowConst ν*‖f l i‖)) := sum_cover φ hφ i _
      _ ≤ ∑ δ,W δ*physRowConst ν*g δ i := sum_le_sum fun δ _ => by
          cases hδ : φ δ i with
          | none => simp only [Option.elim]; have := hW0 δ; positivity
          | some l =>
            simp only [Option.elim]
            rw [hfg δ i l hδ]
            have h1 := hW δ i l hδ
            have h2 : 0 ≤ g δ i := norm_nonneg _
            calc abs (e l ⬝ᵥ c 0 i)*(physRowConst ν*g δ i) ≤ W δ*(physRowConst ν*g δ i) :=
                  mul_le_mul_of_nonneg_right h1 (by positivity)
              _ = _ := by ring

end

end SlabHeat3D
