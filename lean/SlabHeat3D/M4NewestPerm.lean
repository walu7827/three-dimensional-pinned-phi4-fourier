import SlabHeat3D.M4NewLegs
import SlabHeat3D.M4Descent
import SlabHeat3D.Return197Blocks

/-!
# M4: the newest permutations leave the insertion unchanged (le:gr-identities)

growing.tex, proof of le:gr-identities: "a descent of three new legs has symmetry
factor six". In `Sym(Ins a)` a permutation of the `d+3` slots that keeps the three
new slots among themselves (`newest197`, `6·d!` of them, `newest_count197`) only
permutes the three equal position columns and the old legs of the symmetric `a`,
so it leaves `Ins a` unchanged (`ins_newest`).
-/

namespace SlabHeat3D
open Finset EulerSum
variable {I : Type*} [Fintype I] {d : ℕ}
local notation "J" => SlabCoord I

omit [Fintype I] in
theorem labels_inl (i : Fin 3) : labels197 d (.inl i)=firstThree d i := by
  ext; simp [labels197,firstThree]

omit [Fintype I] in
theorem labels_inr (j : Fin d) : labels197 d (.inr j)=⟨3+j.val,by omega⟩ := by
  ext; simp [labels197]; omega

omit [Fintype I] in
theorem tail3_apply (t : Fin (d+3) → J) (j : Fin d) :
    slotTail (slotTail (slotTail t)) j=t ⟨3+j.val,by omega⟩ := by
  simp only [slotTail]; congr 1; ext; simp; omega

omit [Fintype I] in
theorem first3_apply (t : Fin (d+3) → J) :
    t 0=t (firstThree d 0) ∧ slotTail t 0=t (firstThree d 1) ∧ slotTail (slotTail t) 0=t (firstThree d 2) := by
  refine ⟨rfl,?_,?_⟩ <;> simp only [slotTail] <;> congr 1

omit [Fintype I] in
/-- A permutation of the old legs of a symmetric array. -/
theorem sym_tail (a : SlotArray J (d+1)) (ha : SlotSymmetric a) (y : J) (τ : Fin d → J)
    (ρ : Equiv.Perm (Fin d)) : a (slotCons y (τ ∘ ρ))=a (slotCons y τ) := by
  have h := ha (Equiv.Perm.decomposeFin.symm (0,ρ)) (slotCons y τ)
  rw [← h]; congr 1
  funext k
  refine Fin.cases ?_ (fun j => ?_) k
  · simp [slotPerm,slotCons]
  · simp [slotPerm,slotCons,Equiv.Perm.decomposeFin_symm_apply_succ]

/-- **A newest permutation leaves `Ins a` unchanged** (for symmetric `a`). -/
theorem ins_newest (A : Matrix I I ℝ) {a : SlotArray J (d+1)} (ha : SlotSymmetric a)
    {σ : Equiv.Perm (Fin (d+3))} (hσ : σ ∈ newest197 d) (t : Fin (d+3) → J) :
    slotInsert A a (slotPerm σ t)=slotInsert A a t := by
  rw [newest_blocks197,mem_image] at hσ
  obtain ⟨g,_,rfl⟩ := hσ
  set t' := slotPerm (blocks197 g) t
  have hl : ∀ i : Fin 3,t' (firstThree d i)=t (firstThree d (g.1 i)) := by
    intro i
    simp only [t',slotPerm,Equiv.coe_fn_mk,Function.comp_apply]
    rw [← labels_inl,block_left197,labels_inl]
  have hr : slotTail (slotTail (slotTail t'))=(slotTail (slotTail (slotTail t))) ∘ g.2 := by
    funext j
    simp only [tail3_apply,Function.comp_apply,t',slotPerm,Equiv.coe_fn_mk]
    rw [← labels_inr,block_right197,labels_inr]
  obtain ⟨e0,e1,e2⟩ := first3_apply t'
  obtain ⟨f0,f1,f2⟩ := first3_apply t
  simp only [slotInsert,slotCubic]
  rw [e0,e1,e2,f0,f1,f2,hr]
  refine sum_congr rfl fun i _ => ?_
  rw [sym_tail a ha,hl,hl,hl]
  have hp := (Equiv.prod_comp g.1 (fun k => energyPositionRow A i (t (firstThree d k))))
  simp only [Fin.prod_univ_three] at hp
  rw [hp]

theorem allFlow_perm {m : ℕ} (Φ : Matrix J J ℝ) (X : SlotArray J m) (p : Equiv.Perm (Fin m))
    (t : Fin m → J) : allFlow Φ (fun s => X (slotPerm p s)) t=allFlow Φ X (slotPerm p t) := by
  simp only [allFlow,Tensor.genFlow]
  conv_rhs => rw [← (slotPerm p : (Fin m → J) ≃ (Fin m → J)).sum_comp]
  refine sum_congr rfl fun s _ => ?_
  congr 1
  simp only [slotPerm,Equiv.coe_fn_mk,Function.comp_apply]
  exact (Equiv.prod_comp p (fun k => Φ (t k) (s k))).symm

theorem sym_allFlow {m : ℕ} (Φ : Matrix J J ℝ) (X : SlotArray J m) :
    slotSym (allFlow Φ X)=allFlow Φ (slotSym X) := by
  funext t
  simp only [slotSym]
  simp_rw [← allFlow_perm]
  simp only [allFlow,Tensor.genFlow]
  rw [sum_comm,sum_div]
  refine sum_congr rfl fun y _ => ?_
  simp only [slotSym]
  rw [← mul_sum,mul_div_assoc]

theorem ret_add (A : Matrix I I ℝ) (b b' : SlotArray J (d+3)) :
    slotReturnColumn A (b+b')=slotReturnColumn A b+slotReturnColumn A b' := by
  funext t; simp only [slotReturnColumn,Pi.add_apply]
  rcases t 0 with x|i
  · simp
  · simp only [Sum.elim_inr,slotContract,Pi.add_apply,mul_add,sum_add_distrib]

theorem ret_smul (A : Matrix I I ℝ) (c : ℝ) (b : SlotArray J (d+3)) :
    slotReturnColumn A (c • b)=c • slotReturnColumn A b := by
  funext t; simp only [slotReturnColumn,Pi.smul_apply,smul_eq_mul]
  rcases t 0 with x|i
  · simp
  · simp only [Sum.elim_inr,slotContract,Pi.smul_apply,smul_eq_mul,mul_sum]
    refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem flow_add {m : ℕ} (Φ : Matrix J J ℝ) (X Y : SlotArray J m) : allFlow Φ (X+Y)=allFlow Φ X+allFlow Φ Y := by
  funext t; simp [allFlow,Tensor.genFlow,mul_add,sum_add_distrib]

theorem flow_smul {m : ℕ} (Φ : Matrix J J ℝ) (c : ℝ) (X : SlotArray J m) : allFlow Φ (c • X)=c • allFlow Φ X := by
  funext t; simp only [allFlow,Tensor.genFlow,Pi.smul_apply,smul_eq_mul,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem sym_add {m : ℕ} (X Y : SlotArray J m) : slotSym (X+Y)=slotSym X+slotSym Y := by
  funext t; simp [slotSym,sum_add_distrib,add_div]

theorem sym_smul {m : ℕ} (c : ℝ) (X : SlotArray J m) : slotSym (c • X)=c • slotSym X := by
  funext t; simp only [slotSym,Pi.smul_apply,smul_eq_mul,← mul_sum,mul_div_assoc]

/-- The part of `Sym(Ins a)` from permutations moving an old slot into the descent. -/
noncomputable def oldIns (A : Matrix I I ℝ) (a : SlotArray J (d+1)) : SlotArray J (d+3) := fun t =>
  (((d+3).factorial:ℝ))⁻¹*∑ σ ∈ univ \ newest197 d,slotInsert A a (slotPerm σ t)

/-- **`Sym(Ins a)=6d!/(d+3)!·Ins a+old`** for symmetric `a`. -/
theorem sym_ins_split (A : Matrix I I ℝ) {a : SlotArray J (d+1)} (ha : SlotSymmetric a) :
    slotSym (slotInsert A a)=(((6*d.factorial:ℕ):ℝ)/((d+3).factorial:ℝ)) • slotInsert A a+oldIns A a := by
  funext t
  simp only [slotSym,oldIns,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rw [← sum_sdiff (subset_univ (newest197 d)),sum_congr rfl fun σ hσ => ins_newest A ha hσ t,sum_const,
    newest_count197,nsmul_eq_mul]
  push_cast; ring

/-- **The descent after a rise splits into the three new legs and the rest**: for symmetric `a`,
`Sym Ret Sym U^{⊗} Sym Ins a=6d!/(d+3)!·Sym(K_{head}U^{⊗d}a)+Sym Ret U^{⊗}(old)`. -/
theorem descent_split (A : Matrix I I ℝ) (Φ : Matrix J J ℝ) {a : SlotArray J (d+1)} (ha : SlotSymmetric a) :
    slotSym (slotReturnColumn A (slotSym (allFlow Φ (slotSym (slotInsert A a)))))=
      (((6*d.factorial:ℕ):ℝ)/((d+3).factorial:ℝ)) •
        slotSym (fun t => ∑ y,newKer A Φ (t 0) y*tailFlow Φ a (slotCons y (slotTail t)))+
      slotSym (slotReturnColumn A (allFlow Φ (oldIns A a))) := by
  have hs : SlotSymmetric (allFlow Φ (slotSym (slotInsert A a))) := by
    rw [← sym_allFlow]; exact slot_sym_symmetric _
  rw [slot_sym_fixed hs,sym_ins_split A ha,flow_add,flow_smul,ret_add,ret_smul,sym_add,sym_smul,
    show slotReturnColumn A (allFlow Φ (slotInsert A a))=
      fun t => ∑ y,newKer A Φ (t 0) y*tailFlow Φ a (slotCons y (slotTail t)) from
      funext fun t => ret_all_flow_ins A Φ a t]

end SlabHeat3D
