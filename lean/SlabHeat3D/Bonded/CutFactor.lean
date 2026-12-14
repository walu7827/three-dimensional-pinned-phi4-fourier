import SlabHeat3D.Bonded.CutDerivative

/-! # M3, Lemma st-symbol: at cut strength zero the slab decouples

Embed the slab `Fin (N+1)` as the layers `L,…,L+N` of a column
`Fin (n+1)` and cut the two normal bonds leaving it. At strength zero the
column Gibbs weight is the product of the original slab weight and a
weight of the remaining layers, so every slab observable has its
original slab expectation. This is the endpoint `t=0` of the
interpolation of Lemma st-symbol ("lower their strength continuously
from one to zero").
-/

namespace SlabHeat3D.Bonded
open Finset MeasureTheory Function
noncomputable section
set_option backward.isDefEq.respectTransparency false

theorem sum_embed {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β] (e : α → β)
    (he : Injective e) (φ : β → ℝ) (h0 : ∀ b,b ∉ Set.range e → φ b=0) :
    ∑ b,φ b=∑ x,φ (e x) := by
  rw [← Finset.sum_image (fun x _ y _ h => he h)]
  refine (Finset.sum_subset (subset_univ _) fun b _ hb => h0 b ?_).symm
  rintro ⟨x,rfl⟩; exact hb (Finset.mem_image_of_mem _ (mem_univ x))

variable {N L n M : ℕ} [NeZero M]

/-- The slab layers inside the column. -/
def slabLayer (hLN : L+N≤n) (l : Fin (N+1)) : Fin (n+1) := ⟨l.val+L,by omega⟩

def inSlab (L N : ℕ) {n : ℕ} (l : Fin (n+1)) : Prop := L≤l.val ∧ l.val≤L+N

instance (L N n : ℕ) : DecidablePred (inSlab L N (n:=n)) :=
  fun _ => inferInstanceAs (Decidable (_∧_))

def slabSite (hLN : L+N≤n) (s : Site N M) : Site n M := (slabLayer hLN s.1,s.2)

theorem slabSite_injective (hLN : L+N≤n) : Injective (slabSite (M:=M) hLN) := by
  rintro ⟨l,a⟩ ⟨l',a'⟩ h
  simp only [slabSite,slabLayer,Prod.mk.injEq,Fin.mk.injEq] at h
  obtain ⟨h1,rfl⟩ := h
  exact Prod.ext (Fin.ext (by simp only at h1 ⊢; omega)) rfl

theorem slabSite_range (hLN : L+N≤n) (k : Site n M) :
    k ∈ Set.range (slabSite hLN) ↔ inSlab L N k.1 := by
  constructor
  · rintro ⟨s,rfl⟩; simp only [slabSite,slabLayer,inSlab]; omega
  · intro h
    exact ⟨(⟨k.1.val-L,by unfold inSlab at h; omega⟩,k.2),
      Prod.ext (Fin.ext (by simp only [slabSite,slabLayer]; unfold inSlab at h; omega)) rfl⟩

/-- The two bonds leaving the slab. -/
def cutSet (L N n : ℕ) : Finset (Fin n) := univ.filter fun j => j.val+1=L ∨ j.val=L+N

/-- Which of the doubled sites (positions, momenta) lie in the slab. -/
def inSlabK (L N : ℕ) {n M : ℕ} (k : Site n M ⊕ Site n M) : Prop :=
  inSlab L N (Sum.elim (fun s : Site n M => s.1) (fun s => s.1) k)

instance (L N n M : ℕ) : DecidablePred (inSlabK L N (n:=n) (M:=M)) :=
  fun k => inferInstanceAs (Decidable (inSlab L N _))

theorem slabK_injective (hLN : L+N≤n) :
    Injective (Sum.map (slabSite (M:=M) hLN) (slabSite (M:=M) hLN)) :=
  Sum.map_injective.mpr ⟨slabSite_injective hLN,slabSite_injective hLN⟩

theorem slabK_range (hLN : L+N≤n) (k : Site n M ⊕ Site n M) :
    k ∈ Set.range (Sum.map (slabSite (M:=M) hLN) (slabSite (M:=M) hLN)) ↔ inSlabK L N k := by
  rcases k with k|k
  · simp only [inSlabK,Sum.elim_inl,← slabSite_range hLN k]
    constructor
    · rintro ⟨x|x,hx⟩
      · exact ⟨x,Sum.inl_injective hx⟩
      · cases hx
    · rintro ⟨x,rfl⟩; exact ⟨.inl x,rfl⟩
  · simp only [inSlabK,Sum.elim_inr,← slabSite_range hLN k]
    constructor
    · rintro ⟨x|x,hx⟩
      · cases hx
      · exact ⟨x,Sum.inr_injective hx⟩
    · rintro ⟨x,rfl⟩; exact ⟨.inr x,rfl⟩

/-- The doubled slab sites, as the in-slab doubled column sites. -/
def slabEquiv (hLN : L+N≤n) :
    Site N M ⊕ Site N M ≃ {k : Site n M ⊕ Site n M // inSlabK L N k} :=
  (Equiv.ofInjective _ (slabK_injective hLN)).trans
    (Equiv.subtypeEquivRight fun k => slabK_range hLN k)

theorem slabEquiv_apply (hLN : L+N≤n) (x : Site N M ⊕ Site N M) :
    (slabEquiv hLN x).1=Sum.map (slabSite (M:=M) hLN) (slabSite (M:=M) hLN) x := rfl

local notation "R" => fun _ : _ => ℝ

/-- Split the column phase space into the slab phase space and the rest. -/
def splitPhase (hLN : L+N≤n) :
    Phase n M ≃ᵐ Phase N M × ({k : Site n M ⊕ Site n M // ¬inSlabK L N k} → ℝ) :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : Site n M ⊕ Site n M => ℝ)).symm.trans <|
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Site n M ⊕ Site n M => ℝ) (inSlabK L N)).trans <|
  MeasurableEquiv.prodCongr
    ((MeasurableEquiv.piCongrLeft (fun _ : {k : Site n M ⊕ Site n M // inSlabK L N k} => ℝ)
      (slabEquiv hLN)).symm.trans (MeasurableEquiv.sumPiEquivProdPi (fun _ : Site N M ⊕ Site N M => ℝ)))
    (MeasurableEquiv.refl _)

theorem splitPhase_preserving (hLN : L+N≤n) :
    MeasurePreserving (splitPhase (M:=M) hLN) := by
  have h1 := volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : Site n M ⊕ Site n M => ℝ)
  have h2 := volume_preserving_piEquivPiSubtypeProd (fun _ : Site n M ⊕ Site n M => ℝ) (inSlabK L N)
  have h3 := (volume_measurePreserving_piCongrLeft (fun _ : {k : Site n M ⊕ Site n M // inSlabK L N k} => ℝ)
    (slabEquiv hLN)).symm
  have h4 := volume_measurePreserving_sumPiEquivProdPi (fun _ : Site N M ⊕ Site N M => ℝ)
  exact ((h4.comp h3).prod (MeasurePreserving.id volume)).comp (h2.comp h1)

/-- The column point with slab part `u` and remaining part `v`, at a
doubled site. -/
theorem split_symm_apply (hLN : L+N≤n) (u : Phase N M)
    (v : {k : Site n M ⊕ Site n M // ¬inSlabK L N k} → ℝ) (k : Site n M ⊕ Site n M) :
    Sum.elim ((splitPhase hLN).symm (u,v)).1 ((splitPhase hLN).symm (u,v)).2 k=
      if h : inSlabK L N k then Sum.elim u.1 u.2 ((slabEquiv hLN).symm ⟨k,h⟩) else v ⟨k,h⟩ := by
  set w := (Equiv.piEquivPiSubtypeProd (inSlabK L N) (fun _ : Site n M ⊕ Site n M => ℝ)).symm
    (Equiv.piCongrLeft (fun _ => ℝ) (slabEquiv hLN) ((Equiv.sumPiEquivProdPi (fun _ => ℝ)).symm u),v)
  have e : (splitPhase hLN).symm (u,v)=Equiv.sumPiEquivProdPi (fun _ => ℝ) w := rfl
  have ew : Sum.elim ((splitPhase hLN).symm (u,v)).1 ((splitPhase hLN).symm (u,v)).2 k=w k := by
    rw [e]; rcases k with k|k <;> rfl
  rw [ew]
  simp only [w,Equiv.piEquivPiSubtypeProd_symm_apply]
  split_ifs with h
  · have : (⟨k,h⟩ : {k // inSlabK L N k})=slabEquiv hLN ((slabEquiv hLN).symm ⟨k,h⟩) :=
      ((slabEquiv hLN).apply_symm_apply _).symm
    rw [this,Equiv.piCongrLeft_apply_apply,Equiv.apply_symm_apply]
    rcases (slabEquiv hLN).symm ⟨k,h⟩ with x|x <;> rfl
  · rfl

theorem slabEquiv_symm_inl (hLN : L+N≤n) (s : Site N M) (h) :
    (slabEquiv hLN).symm ⟨.inl (slabSite hLN s),h⟩=.inl s :=
  (slabEquiv hLN).symm_apply_eq.mpr (Subtype.ext rfl)

theorem slabEquiv_symm_inr (hLN : L+N≤n) (s : Site N M) (h) :
    (slabEquiv hLN).symm ⟨.inr (slabSite hLN s),h⟩=.inr s :=
  (slabEquiv hLN).symm_apply_eq.mpr (Subtype.ext rfl)

theorem inSlab_slabSite (hLN : L+N≤n) (s : Site N M) : inSlab L N (slabSite hLN s).1 :=
  (slabSite_range hLN _).mp ⟨s,rfl⟩

theorem split_slab_q (hLN : L+N≤n) (u : Phase N M) (v) (s : Site N M) :
    ((splitPhase hLN).symm (u,v)).1 (slabSite hLN s)=u.1 s := by
  have := split_symm_apply hLN u v (.inl (slabSite hLN s))
  simp only [Sum.elim_inl] at this
  rw [this,dif_pos (show inSlabK L N (.inl (slabSite hLN s) : Site n M ⊕ Site n M) from inSlab_slabSite hLN s),slabEquiv_symm_inl]; rfl

theorem split_slab_p (hLN : L+N≤n) (u : Phase N M) (v) (s : Site N M) :
    ((splitPhase hLN).symm (u,v)).2 (slabSite hLN s)=u.2 s := by
  have := split_symm_apply hLN u v (.inr (slabSite hLN s))
  simp only [Sum.elim_inr] at this
  rw [this,dif_pos (show inSlabK L N (.inr (slabSite hLN s) : Site n M ⊕ Site n M) from inSlab_slabSite hLN s),slabEquiv_symm_inr]; rfl

/-- Values of the three points `(u,v)`, `(u,0)`, `(0,v)` at a site. -/
theorem split_sides (hLN : L+N≤n) (u : Phase N M) (v) (k : Site n M) :
    let x := (splitPhase hLN).symm (u,v)
    let y := (splitPhase hLN).symm (u,0)
    let z := (splitPhase hLN).symm (0,v)
    (inSlab L N k.1 → y.1 k=x.1 k ∧ y.2 k=x.2 k ∧ z.1 k=0 ∧ z.2 k=0) ∧
    (¬inSlab L N k.1 → y.1 k=0 ∧ y.2 k=0 ∧ z.1 k=x.1 k ∧ z.2 k=x.2 k) := by
  intro x y z
  have A (w : Phase N M) (v') := split_symm_apply hLN w v' (.inl k)
  have B (w : Phase N M) (v') := split_symm_apply hLN w v' (.inr k)
  simp only [Sum.elim_inl,Sum.elim_inr] at A B
  have i1 : inSlabK L N (.inl k : Site n M ⊕ Site n M) ↔ inSlab L N k.1 := Iff.rfl
  have i2 : inSlabK L N (.inr k : Site n M ⊕ Site n M) ↔ inSlab L N k.1 := Iff.rfl
  constructor
  · intro h
    refine ⟨?_,?_,?_,?_⟩
    · simp only [x,y,A,dif_pos (i1.mpr h)]
    · simp only [x,y,B,dif_pos (i2.mpr h)]
    · simp only [z,A,dif_pos (i1.mpr h)]
      rcases (slabEquiv hLN).symm ⟨.inl k,i1.mpr h⟩ with w|w <;> rfl
    · simp only [z,B,dif_pos (i2.mpr h)]
      rcases (slabEquiv hLN).symm ⟨.inr k,i2.mpr h⟩ with w|w <;> rfl
  · intro h
    refine ⟨?_,?_,?_,?_⟩
    · simp only [y,A,dif_neg (fun h' => h (i1.mp h'))]; rfl
    · simp only [y,B,dif_neg (fun h' => h (i2.mp h'))]; rfl
    · simp only [x,z,A,dif_neg (fun h' => h (i1.mp h'))]
    · simp only [x,z,B,dif_neg (fun h' => h (i2.mp h'))]

theorem split_off_q (hLN : L+N≤n) (u : Phase N M) (k : Site n M) (h : ¬inSlab L N k.1) :
    ((splitPhase hLN).symm (u,0)).1 k=0 := ((split_sides hLN u 0 k).2 h).1

theorem split_off_p (hLN : L+N≤n) (u : Phase N M) (k : Site n M) (h : ¬inSlab L N k.1) :
    ((splitPhase hLN).symm (u,0)).2 k=0 := ((split_sides hLN u 0 k).2 h).2.1

/-! ## The Hamiltonian separates at cut strength zero -/

section sep
variable {ι : Type*} [Fintype ι] (D : ι → Prop) [DecidablePred D] (a b c : ι → ℝ)
  (hA : ∀ k,D k → b k=a k ∧ c k=0) (hB : ∀ k,¬D k → b k=0 ∧ c k=a k)
include hA hB

theorem site_sep (φ : ℝ → ℝ) (h0 : φ 0=0) :
    ∑ k,φ (a k)=∑ k,φ (b k)+∑ k,φ (c k) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h : D k
  · obtain ⟨e1,e2⟩ := hA k h; rw [e1,e2,h0,add_zero]
  · obtain ⟨e1,e2⟩ := hB k h; rw [e1,e2,h0,zero_add]

theorem pair_sep (π : ι → ι) (hπ : ∀ k,D (π k) ↔ D k) (ψ : ℝ → ℝ → ℝ) (h0 : ψ 0 0=0) :
    ∑ k,ψ (a k) (a (π k))=∑ k,ψ (b k) (b (π k))+∑ k,ψ (c k) (c (π k)) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h : D k
  · obtain ⟨e1,e2⟩ := hA k h; obtain ⟨e3,e4⟩ := hA (π k) ((hπ k).mpr h)
    rw [e1,e2,e3,e4,h0,add_zero]
  · obtain ⟨e1,e2⟩ := hB k h; obtain ⟨e3,e4⟩ := hB (π k) (fun h' => h ((hπ k).mp h'))
    rw [e1,e2,e3,e4,h0,zero_add]
end sep

theorem cut_zero_w (j : Fin n) :
    @bondW n (cutBonds (cutSet L N n) 0) j=if j ∈ cutSet L N n then 0 else 1 := by
  unfold bondW; rw [cutBonds_w,clampUnit_of_mem (⟨le_rfl,zero_le_one⟩ : (0:ℝ) ∈ Set.Icc (0:ℝ) 1)]

theorem uncut_side (j : Fin n) (hj : j ∉ cutSet L N n) (x : Face M) :
    inSlab L N ((j.succ,x) : Site n M).1 ↔ inSlab L N ((j.castSucc,x) : Site n M).1 := by
  simp only [cutSet,Finset.mem_filter,mem_univ,true_and,not_or] at hj
  simp only [inSlab,Fin.val_succ,Fin.coe_castSucc]
  omega

/-- At cut strength zero the column Hamiltonian is the sum of the
Hamiltonians of the slab part and of the rest. -/
theorem hamiltonian_sep (ν g ε : ℝ) (x y z : Phase n M)
    (h : ∀ k : Site n M,(inSlab L N k.1 → y.1 k=x.1 k ∧ y.2 k=x.2 k ∧ z.1 k=0 ∧ z.2 k=0) ∧
      (¬inSlab L N k.1 → y.1 k=0 ∧ y.2 k=0 ∧ z.1 k=x.1 k ∧ z.2 k=x.2 k)) :
    @hamiltonian n M _ (cutBonds (cutSet L N n) 0) ν g ε x.1 x.2=
      @hamiltonian n M _ (cutBonds (cutSet L N n) 0) ν g ε y.1 y.2+
      @hamiltonian n M _ (cutBonds (cutSet L N n) 0) ν g ε z.1 z.2 := by
  let D := fun k : Site n M => inSlab L N k.1
  have hq := site_sep D x.1 y.1 z.1 (fun k hk => ⟨(h k).1 hk |>.1,(h k).1 hk |>.2.2.1⟩)
    (fun k hk => ⟨(h k).2 hk |>.1,(h k).2 hk |>.2.2.1⟩)
  have hp := site_sep D x.2 y.2 z.2 (fun k hk => ⟨(h k).1 hk |>.2.1,(h k).1 hk |>.2.2.2⟩)
    (fun k hk => ⟨(h k).2 hk |>.2.1,(h k).2 hk |>.2.2.2⟩)
  have pq := pair_sep D x.1 y.1 z.1 (fun k hk => ⟨(h k).1 hk |>.1,(h k).1 hk |>.2.2.1⟩)
    (fun k hk => ⟨(h k).2 hk |>.1,(h k).2 hk |>.2.2.1⟩)
  have e1 := hp (fun t => t^2/2) (by norm_num)
  have e2 := hq (fun t => ν^2*t^2/2+ε*t^4/4) (by norm_num)
  have e3 := pq (fun k => (k.1,shiftY k.2)) (fun _ => Iff.rfl) (fun s t => (t-s)^2) (by norm_num)
  have e4 := pq (fun k => (k.1,shiftZ k.2)) (fun _ => Iff.rfl) (fun s t => (t-s)^2) (by norm_num)
  have e5 : (∑ j : Fin n,∑ a : Face M,@bondW n (cutBonds (cutSet L N n) 0) j*
      (x.1 (j.succ,a)-x.1 (j.castSucc,a))^2)=
      (∑ j : Fin n,∑ a : Face M,@bondW n (cutBonds (cutSet L N n) 0) j*(y.1 (j.succ,a)-y.1 (j.castSucc,a))^2)+
      ∑ j : Fin n,∑ a : Face M,@bondW n (cutBonds (cutSet L N n) 0) j*(z.1 (j.succ,a)-z.1 (j.castSucc,a))^2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [cut_zero_w]
    split_ifs with hj
    · ring
    · have s := uncut_side j hj a
      by_cases hs : inSlab L N ((j.succ,a) : Site n M).1
      · obtain ⟨a1,-,a3,-⟩ := (h (j.succ,a)).1 hs
        obtain ⟨b1,-,b3,-⟩ := (h (j.castSucc,a)).1 (s.mp hs)
        rw [a1,a3,b1,b3]; ring
      · obtain ⟨a1,-,a3,-⟩ := (h (j.succ,a)).2 hs
        obtain ⟨b1,-,b3,-⟩ := (h (j.castSucc,a)).2 (fun h' => hs (s.mpr h'))
        rw [a1,a3,b1,b3]; ring
  simp only [hamiltonian,potential]
  simp only at e1 e2 e3 e4
  have t (w : Phase n M) : (∑ s : Site n M,((w.1 (s.1,shiftY s.2)-w.1 s)^2+(w.1 (s.1,shiftZ s.2)-w.1 s)^2))=
      (∑ s : Site n M,(w.1 (s.1,shiftY s.2)-w.1 s)^2)+∑ s : Site n M,(w.1 (s.1,shiftZ s.2)-w.1 s)^2 :=
    Finset.sum_add_distrib
  rw [t,t,t,e1,e2,e3,e4,e5]
  ring

/-- The normal bonds of the slab inside the column. -/
def slabBond (hLN : L+N≤n) (j : Fin N) : Fin n := ⟨j.val+L,by omega⟩

theorem slabBond_injective (hLN : L+N≤n) : Injective (slabBond hLN) := by
  intro j j' h; simp only [slabBond,Fin.mk.injEq] at h; exact Fin.ext (by omega)

/-- **The slab part carries exactly the original slab Hamiltonian.** -/
theorem hamiltonian_slab (hLN : L+N≤n) (ν g ε : ℝ) (u : Phase N M) :
    @hamiltonian n M _ (cutBonds (cutSet L N n) 0) ν g ε ((splitPhase hLN).symm (u,0)).1
      ((splitPhase hLN).symm (u,0)).2=SlabHeat3D.hamiltonian ν g ε u.1 u.2 := by
  set y := (splitPhase hLN).symm (u,(0 : {k : Site n M ⊕ Site n M // ¬inSlabK L N k} → ℝ))
  have off (k : Site n M) (hk : k ∉ Set.range (slabSite (M:=M) hLN)) : y.1 k=0 ∧ y.2 k=0 := by
    have h : ¬inSlab L N k.1 := fun h => hk ((slabSite_range hLN k).mpr h)
    exact ⟨split_off_q hLN u k h,split_off_p hLN u k h⟩
  have on1 (s : Site N M) : y.1 (slabSite hLN s)=u.1 s := split_slab_q hLN u 0 s
  have on2 (s : Site N M) : y.2 (slabSite hLN s)=u.2 s := split_slab_p hLN u 0 s
  have inj := slabSite_injective (M:=M) hLN
  have e1 : (∑ k : Site n M,y.2 k^2/2)=∑ s : Site N M,u.2 s^2/2 := by
    rw [sum_embed _ inj _ fun k hk => by rw [(off k hk).2]; ring]
    simp only [on2]
  have e2 : (∑ k : Site n M,(ν^2*y.1 k^2/2+ε*y.1 k^4/4))=∑ s : Site N M,(ν^2*u.1 s^2/2+ε*u.1 s^4/4) := by
    rw [sum_embed _ inj _ fun k hk => by rw [(off k hk).1]; ring]
    simp only [on1]
  have offT (k : Site n M) (hk : k ∉ Set.range (slabSite (M:=M) hLN)) (b : Face M) :
      y.1 (k.1,b)=0 := by
    refine (off (k.1,b) fun ⟨s,hs⟩ => hk ?_).1
    have h : inSlab L N k.1 := by
      have := congrArg Prod.fst hs; simp only at this; rw [← this]; exact inSlab_slabSite hLN s
    exact (slabSite_range hLN k).mpr h
  have e3 : (∑ k : Site n M,((y.1 (k.1,shiftY k.2)-y.1 k)^2+(y.1 (k.1,shiftZ k.2)-y.1 k)^2))=
      ∑ s : Site N M,((u.1 (s.1,shiftY s.2)-u.1 s)^2+(u.1 (s.1,shiftZ s.2)-u.1 s)^2) := by
    rw [sum_embed _ inj _ fun k hk => by rw [(off k hk).1,offT k hk,offT k hk]; ring]
    refine Finset.sum_congr rfl fun s _ => ?_
    have a1 : y.1 ((slabSite hLN s).1,shiftY (slabSite hLN s).2)=u.1 (s.1,shiftY s.2) := on1 (s.1,shiftY s.2)
    have a2 : y.1 ((slabSite hLN s).1,shiftZ (slabSite hLN s).2)=u.1 (s.1,shiftZ s.2) := on1 (s.1,shiftZ s.2)
    rw [a1,a2,on1]
  have e4 : (∑ j : Fin n,∑ a : Face M,@bondW n (cutBonds (cutSet L N n) 0) j*(y.1 (j.succ,a)-y.1 (j.castSucc,a))^2)=
      ∑ j : Fin N,∑ a : Face M,(u.1 (j.succ,a)-u.1 (j.castSucc,a))^2 := by
    rw [sum_embed _ (slabBond_injective hLN) _ ?_]
    · refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => ?_
      have hj : slabBond hLN j ∉ cutSet L N n := by
        simp only [cutSet,slabBond,Finset.mem_filter,mem_univ,true_and]; omega
      rw [cut_zero_w,if_neg hj,one_mul]
      have b1 : (((slabBond hLN j).succ,a) : Site n M)=slabSite hLN (j.succ,a) :=
        Prod.ext (Fin.ext (by simp [slabBond,slabSite,slabLayer]; omega)) rfl
      have b2 : (((slabBond hLN j).castSucc,a) : Site n M)=slabSite hLN (j.castSucc,a) :=
        Prod.ext (Fin.ext (by simp [slabBond,slabSite,slabLayer])) rfl
      rw [b1,b2,on1,on1]
    · intro j hj
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [cut_zero_w]
      split_ifs with hc
      · ring
      · have hr : ¬(L≤j.val ∧ j.val<L+N) := fun ⟨h1,h2⟩ => hj ⟨⟨j.val-L,by omega⟩,Fin.ext (by simp [slabBond]; omega)⟩
        simp only [cutSet,Finset.mem_filter,mem_univ,true_and,not_or] at hc
        have o1 : ¬inSlab L N ((j.succ,a) : Site n M).1 := by
          simp only [inSlab,Fin.val_succ]; omega
        have o2 : ¬inSlab L N ((j.castSucc,a) : Site n M).1 := by
          simp only [inSlab,Fin.coe_castSucc]; omega
        rw [split_off_q hLN u _ o1,split_off_q hLN u _ o2]; ring
  simp only [hamiltonian,potential,SlabHeat3D.hamiltonian,SlabHeat3D.potential]
  rw [e1,e2,e3,e4]

theorem split_apply_fst_q (hLN : L+N≤n) (x : Phase n M) (s : Site N M) :
    ((splitPhase hLN x).1).1 s=x.1 (slabSite hLN s) := by
  conv_rhs => rw [← (splitPhase hLN).symm_apply_apply x]
  rw [show splitPhase hLN x=((splitPhase hLN x).1,(splitPhase hLN x).2) from rfl,split_slab_q]

theorem split_apply_fst_p (hLN : L+N≤n) (x : Phase n M) (s : Site N M) :
    ((splitPhase hLN x).1).2 s=x.2 (slabSite hLN s) := by
  conv_rhs => rw [← (splitPhase hLN).symm_apply_apply x]
  rw [show splitPhase hLN x=((splitPhase hLN x).1,(splitPhase hLN x).2) from rfl,split_slab_p]

/-- **At cut strength zero every slab observable has its original slab
expectation.** -/
theorem cut_zero_slab {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε) (hLN : L+N≤n)
    (F : Phase N M → ℝ) :
    (∫ x,F (splitPhase hLN x).1 ∂cutLaw (cutSet L N n) ν g ε 0)=∫ u,F u ∂SlabHeat3D.gibbs N M ν g ε := by
  rw [← SlabHeat3D.static_law_actual ν g ε (0 : Field N M),
    SlabHeat3D.static_expectation hν hg he 0 (fun _ => le_rfl) ⟨zero_le_one,le_rfl⟩,
    cut_expectation hν hg he]
  set B := {k : Site n M ⊕ Site n M // ¬inSlabK L N k} → ℝ
  set wN := fun u : Phase N M => SlabHeat3D.staticWeight ν g ε 0 1 u
  set wB := fun v : B => Real.exp (-@hamiltonian n M _ (cutBonds (cutSet L N n) 0) ν g ε
    ((splitPhase hLN).symm (0,v)).1 ((splitPhase hLN).symm (0,v)).2)
  have pres := (splitPhase_preserving (M:=M) hLN).symm
  have fac (y : Phase N M × B) : cutWeight (cutSet L N n) ν g ε 0 ((splitPhase hLN).symm y)=wN y.1*wB y.2 := by
    obtain ⟨u,v⟩ := y
    have hs := hamiltonian_sep (L:=L) (N:=N) ν g ε _ _ _ (split_sides hLN u v)
    rw [hamiltonian_slab] at hs
    simp only [cutWeight,staticWeight,wN,wB,SlabHeat3D.staticWeight,sub_self,zero_mul,add_zero]
    rw [hs,← Real.exp_add]; congr 1; ring
  have num : (∫ x,cutWeight (cutSet L N n) ν g ε 0 x*F (splitPhase hLN x).1)=
      (∫ u,wN u*F u)*∫ v,wB v := by
    rw [← pres.integral_comp' (g:=fun x => cutWeight (cutSet L N n) ν g ε 0 x*F (splitPhase hLN x).1)]
    simp only [MeasurableEquiv.apply_symm_apply,fac]
    rw [← integral_prod_mul (μ:=volume) (ν:=volume)]
    · congr 1; funext y; ring
  have mass : cutMass (cutSet L N n) M ν g ε 0=SlabHeat3D.staticMass ν g ε (0 : Field N M) 1*∫ v,wB v := by
    have := pres.integral_comp' (g:=fun x => cutWeight (cutSet L N n) ν g ε 0 x)
    simp only [fac] at this
    have p := integral_prod_mul (μ:=(volume : Measure (Phase N M))) (ν:=(volume : Measure B)) wN wB
    rw [← Measure.volume_eq_prod] at p
    rw [p] at this; exact this.symm
  have hZB : (∫ v,wB v)≠0 := by
    intro h0; have := cut_mass_pos hν hg he (cutSet L N n) (M:=M) 0
    rw [mass,h0,mul_zero] at this; exact lt_irrefl _ this
  rw [num,mass,mul_div_mul_right _ _ hZB]

/-- At full strength the bonded column is the original column. -/
theorem cut_one_law (S : Finset (Fin n)) (ν g ε : ℝ) :
    cutLaw S ν g ε 1=SlabHeat3D.gibbs n M ν g ε := by
  rw [← SlabHeat3D.static_law_actual ν g ε (0 : Field n M)]
  have hw : ∀ x : Phase n M,@staticWeight n M _ (cutBonds S 1) ν g ε 0 1 x=SlabHeat3D.staticWeight ν g ε 0 1 x := by
    intro x
    have : ∀ j,@bondW n (cutBonds S 1) j=1 := fun j => by
      unfold bondW; rw [cutBonds_w,clampUnit_of_mem (⟨zero_le_one,le_rfl⟩ : (1:ℝ) ∈ Set.Icc (0:ℝ) 1)]
      split_ifs <;> rfl
    simp only [staticWeight,SlabHeat3D.staticWeight,hamiltonian,potential,SlabHeat3D.hamiltonian,
      SlabHeat3D.potential,this,one_mul,tiltEnergy,SlabHeat3D.tiltEnergy]
  unfold cutLaw staticLaw SlabHeat3D.staticLaw staticMass SlabHeat3D.staticMass
  simp only [hw]

theorem slab_distance_embed (hLN : L+N≤n) (i j : Site N M) :
    slabDistance (slabSite hLN i) (slabSite hLN j)=slabDistance i j := by
  unfold slabDistance slabSteps
  simp only [slabSite,slabLayer]
  push_cast; ring_nf

theorem cut_gap_sum {a : ℝ} (ha : 0≤a) (hLN : L+N≤n) (i : Site N M) :
    (∑ l ∈ cutSet L N n,Real.exp (-a*layerGap (slabSite hLN i) l.castSucc/6))≤
      2*Real.exp (-a*((min i.1.val (N-i.1.val) : ℕ) : ℝ)/6) := by
  have hi := i.1.isLt
  have one (l : Fin n) (hl : l ∈ cutSet L N n) :
      Real.exp (-a*layerGap (slabSite hLN i) l.castSucc/6)≤Real.exp (-a*((min i.1.val (N-i.1.val) : ℕ) : ℝ)/6) := by
    apply Real.exp_le_exp.mpr
    simp only [cutSet,Finset.mem_filter,mem_univ,true_and] at hl
    have : ((min i.1.val (N-i.1.val) : ℕ) : ℝ)≤layerGap (slabSite hLN i) l.castSucc := by
      unfold layerGap; simp only [slabSite,slabLayer,Fin.coe_castSucc]
      rcases hl with h|h
      · have e : ((l.val:ℤ)-(i.1.val+L:ℕ)).natAbs=i.1.val+1 := by omega
        rw [e]; exact Nat.cast_le.mpr ((min_le_left _ _).trans (Nat.le_succ _))
      · have e : ((l.val:ℤ)-(i.1.val+L:ℕ)).natAbs=N-i.1.val := by omega
        rw [e]; exact Nat.cast_le.mpr (min_le_right _ _)
    nlinarith
  have card : (cutSet L N n).card≤2 := by
    have : cutSet L N n ⊆ (univ.filter fun j : Fin n => j.val+1=L) ∪ (univ.filter fun j : Fin n => j.val=L+N) := by
      intro j hj; simp only [cutSet,Finset.mem_filter,mem_univ,true_and,Finset.mem_union] at hj ⊢; exact hj
    refine (Finset.card_le_card this).trans ((Finset.card_union_le _ _).trans ?_)
    have c (P : ℕ) : (univ.filter fun j : Fin n => j.val=P).card≤1 :=
      Finset.card_le_one.mpr fun x hx y hy => by
        simp only [Finset.mem_filter,mem_univ,true_and] at hx hy; exact Fin.ext (by omega)
    have c' : (univ.filter fun j : Fin n => j.val+1=L).card≤1 :=
      Finset.card_le_one.mpr fun x hx y hy => by
        simp only [Finset.mem_filter,mem_univ,true_and] at hx hy; exact Fin.ext (by omega)
    linarith [c (L+N)]
  calc (∑ l ∈ cutSet L N n,Real.exp (-a*layerGap (slabSite hLN i) l.castSucc/6))
      ≤ ∑ l ∈ cutSet L N n,Real.exp (-a*((min i.1.val (N-i.1.val) : ℕ) : ℝ)/6) := Finset.sum_le_sum one
    _ = (cutSet L N n).card*Real.exp (-a*((min i.1.val (N-i.1.val) : ℕ) : ℝ)/6) := by
        rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast card) (Real.exp_pos _).le

/-- **Slab against long column (Lemma st-symbol, first step).** The
moments `μ[q_i^p q_j]` (`p=1`: `Σ`; `p=3`: `N₃`) of the slab and of
any longer column containing it differ by at most
`C e^{-a d(i,j)/3} e^{-a min(i,N-i)/6}`, uniformly in the column, the
slab, the period and the position of the slab. -/
theorem slab_column_two_point {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε) {p : ℕ} (hp : Odd p)
    (hp4 : p≤4) (hLN : L+N≤n) (i j : Site N M) :
    |(∫ x,x.1 (slabSite hLN i)^p*x.1 (slabSite hLN j) ∂SlabHeat3D.gibbs n M ν g ε)-
      ∫ u,u.1 i^p*u.1 j ∂SlabHeat3D.gibbs N M ν g ε|≤
      2*cutConst ν g*Real.exp (-slabDecayRate ν g*slabDistance i j/3)*
        Real.exp (-slabDecayRate ν g*((min i.1.val (N-i.1.val) : ℕ) : ℝ)/6) := by
  have a0 := (slab_decay_pos hν hg).le
  have C0 : 0≤cutConst ν g := by
    unfold cutConst; have := splitConst_nonneg hν hg; positivity
  have z := cut_zero_slab hν hg he hLN (fun u => u.1 i^p*u.1 j)
  simp only [split_apply_fst_q] at z
  rw [← cut_one_law (cutSet L N n),← z]
  refine (cut_comparison hν hg he hp hp4 (cutSet L N n) _ _).trans ?_
  rw [slab_distance_embed]
  have := cut_gap_sum a0 hLN i
  calc cutConst ν g*Real.exp (-slabDecayRate ν g*slabDistance i j/3)*
        ∑ l ∈ cutSet L N n,Real.exp (-slabDecayRate ν g*layerGap (slabSite hLN i) l.castSucc/6)
      ≤ cutConst ν g*Real.exp (-slabDecayRate ν g*slabDistance i j/3)*
        (2*Real.exp (-slabDecayRate ν g*((min i.1.val (N-i.1.val) : ℕ) : ℝ)/6)) :=
        mul_le_mul_of_nonneg_left this (by positivity)
    _ = _ := by ring

end
end SlabHeat3D.Bonded
