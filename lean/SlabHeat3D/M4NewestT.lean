import SlabHeat3D.M4SymRec

/-!
# M4: the newest descent is `-6𝖳(t)` in the factorial inner product

dressed.tex (graded.tex:250) and le:gr-identities: in the factorial inner product
`𝖣^↓=-𝖱^♯` with `𝖱^♯=(d+3)!/(d+1)!·𝖱^*` (`descL`), and
`𝖳_m(t)=∑_hK(t)_h∏_{r≠h}U_r(t)` (`tOp`). For symmetric `x`,
`𝖣^↓e^{τ𝖢}𝖱x=-6𝖳_{d+1}(τ)x-(d+3)!/(d+1)!(d+1)²·Sym Ret U^{⊗}(old)` (`desc_rise_T`):
the "symmetry factor six" with the other legs propagated along the same time.
-/

namespace SlabHeat3D
open Finset Function Tensor
variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "J" => SlabCoord I

/-- `𝖳_m(t)`: `K` on one leg, `Φ` on the others, summed over the leg. -/
def tOp {m : ℕ} (K Φ : Matrix J J ℝ) (X : SlotArray J m) : SlotArray J m := fun t =>
  ∑ h,genFlow (update (fun _ => Φ) h K) X t

omit [Fintype I] [DecidableEq I] in
theorem sum_perm_zero {d : ℕ} (f : Fin (d+1) → ℝ) :
    ∑ p : Equiv.Perm (Fin (d+1)),f (p 0)=(d.factorial:ℝ)*∑ h,f h := by
  have e : ∀ k : Fin (d+1),∑ p : Equiv.Perm (Fin (d+1)),f (p k)=∑ p : Equiv.Perm (Fin (d+1)),f (p 0) := by
    intro k
    rw [← Equiv.sum_comp (Equiv.mulRight (Equiv.swap 0 k))]
    simp
  have h1 : ∑ k : Fin (d+1),∑ p : Equiv.Perm (Fin (d+1)),f (p k)=((d:ℝ)+1)*∑ p : Equiv.Perm (Fin (d+1)),f (p 0) := by
    simp_rw [e]; rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; push_cast; ring
  have h2 : ∑ k : Fin (d+1),∑ p : Equiv.Perm (Fin (d+1)),f (p k)=((d+1).factorial:ℝ)*∑ h,f h := by
    rw [sum_comm]
    simp_rw [Equiv.sum_comp]
    rw [sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]
  rw [h1,Nat.factorial_succ] at h2
  push_cast at h2
  have : (0:ℝ)<(d:ℝ)+1 := by positivity
  exact mul_left_cancel₀ this.ne' (by rw [h2]; ring)

/-- **`Sym(K_0∏_{r≠0}Φ_r X)=𝖳X/(d+1)`** for symmetric `X`. -/
theorem sym_head {d : ℕ} (K Φ : Matrix J J ℝ) {X : SlotArray J (d+1)} (hX : SlotSymmetric X) :
    slotSym (genFlow (update (fun _ => Φ) 0 K) X)=(((d:ℝ)+1)⁻¹) • tOp K Φ X := by
  funext t
  simp only [slotSym,tOp,Pi.smul_apply,smul_eq_mul]
  have e : ∀ p : Equiv.Perm (Fin (d+1)),genFlow (update (fun _ => Φ) 0 K) X (slotPerm p t)=
      genFlow (update (fun _ => Φ) (p 0) K) X t := by
    intro p
    rw [genFlow_perm]
    congr 1
    · funext k
      by_cases hk : k=p 0
      · subst hk
        have : p.symm (p 0)=0 := p.symm_apply_apply 0
        rw [this,update_self,update_self]
      · rw [update_of_ne hk,update_of_ne (fun h => hk (by rw [← h]; simp))]
    · funext s; exact hX p s
  simp_rw [e]
  rw [sum_perm_zero (fun h => genFlow (update (fun _ => Φ) h K) X t),Nat.factorial_succ]
  push_cast
  have : (0:ℝ)<(d:ℝ)+1 := by positivity
  have : (0:ℝ)<(d.factorial:ℝ) := by exact_mod_cast d.factorial_pos
  field_simp

omit [DecidableEq I] in
theorem head_genFlow {d : ℕ} (A : Matrix I I ℝ) (Φ : Matrix J J ℝ) (a : SlotArray J (d+1)) :
    (fun t => ∑ y,newKer A Φ (t 0) y*tailFlow Φ a (slotCons y (slotTail t)))=
      genFlow (update (fun _ => Φ) 0 (newKer A Φ)) a := by
  funext t
  simp only [genFlow,tailFlow,slot_head_cons]
  rw [← (Fin.consEquiv fun _ : Fin (d+1) => J).sum_comp,Fintype.sum_prod_type]
  refine sum_congr rfl fun y _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  simp only [Fin.consEquiv_apply,Fin.prod_univ_succ,update_self,Fin.cons_zero,Fin.cons_succ]
  have : ∀ k : Fin d,update (fun _ : Fin (d+1) => Φ) 0 (newKer A Φ) k.succ=Φ := fun k =>
    update_of_ne (Fin.succ_ne_zero k) _ _
  simp only [this,slotTail,slotCons,Fin.cons_succ]
  rw [mul_assoc]; rfl

/-- **`𝖣^↓` in the factorial inner product**: `-(d+3)!/(d+1)!·𝖱^*`. -/
noncomputable def descL (A : Matrix I I ℝ) (d : ℕ) : Ten J (d+3) →L[ℝ] Ten J (d+1) :=
  (-(((d+3).factorial:ℝ)/((d+1).factorial:ℝ))) • ContinuousLinearMap.adjoint (riseL A d)

/-- **The newest descent is `-6𝖳(τ)`.** -/
theorem desc_rise_T (A : Matrix I I ℝ) (M : Matrix J J ℝ) (τ : ℝ) (d : ℕ) (x : Ten J (d+1))
    (hx : SlotSymmetric x.ofLp) :
    (descL A d (NormedSpace.exp (τ • cSum (j:=d+3) M) (riseL A d x))).ofLp=
      -((6:ℝ) • tOp (newKer A (FiniteMin.flowMat M τ)) (FiniteMin.flowMat M τ) x.ofLp+
        ((((d+3).factorial:ℝ)/((d+1).factorial:ℝ))*((d:ℝ)+1)^2) •
          slotSym (slotReturnColumn A (allFlow (FiniteMin.flowMat M τ) (oldIns A x.ofLp)))) := by
  have h := descent_rise A M τ d x hx
  rw [head_genFlow,sym_head _ _ hx] at h
  simp only [descL,ContinuousLinearMap.smul_apply,WithLp.ofLp_smul,h]
  have f1 : ((d+3).factorial:ℝ)=((d:ℝ)+3)*((d:ℝ)+2)*((d+1).factorial:ℝ) := by
    rw [show d+3=(d+1)+1+1 from rfl,Nat.factorial_succ,Nat.factorial_succ]; push_cast; ring
  have f2 : ((d+1).factorial:ℝ)=((d:ℝ)+1)*(d.factorial:ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have p0 : (0:ℝ)<(d:ℝ)+1 := by positivity
  have p1 : (0:ℝ)<(d.factorial:ℝ) := by exact_mod_cast d.factorial_pos
  rw [smul_add,smul_smul,smul_smul,smul_add,smul_smul,smul_smul,neg_add]
  congr 1
  · rw [← neg_smul]; congr 1
    push_cast
    rw [f1,f2]; field_simp
  · rw [← neg_smul]; congr 1; ring

end SlabHeat3D
