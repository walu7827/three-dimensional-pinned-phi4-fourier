import SlabHeat3D.SlotContraction
import SlabHeat3D.M4TenFlow

/-!
# M4: a descent of the three new legs (le:gr-identities)

growing.tex, proof of le:gr-identities: "a descent of three new legs has
symmetry factor six and gives $T_{\rm ret}$". Exactly: the insertion puts
$a_i^{\otimes3}$ on the first three slots from the momentum label $i$ of the head;
after $U(t)^{\otimes(d+3)}$ (`allFlow`) the return column reads the three slots with
$a_{i'}$ and gives $(a_{i'}\cdot U(t)a_i)^3$ (`newKer`, the momentum block of
`kernel197`) on the head and $U(t)$ on the other slots (`ret_all_flow_ins`).
-/
namespace SlabHeat3D
open Finset
variable {I : Type*} [Fintype I] {d : ℕ}
local notation "J" => SlabCoord I

theorem sum_rev4 {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (f : α → β → γ → δ → ℝ) : ∑ a,∑ b,∑ c,∑ e,f a b c e=∑ e,∑ c,∑ b,∑ a,f a b c e := by
  calc _ = ∑ a,∑ b,∑ e,∑ c,f a b c e := sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_comm
    _ = ∑ a,∑ e,∑ b,∑ c,f a b c e := sum_congr rfl fun a _ => sum_comm
    _ = ∑ e,∑ a,∑ b,∑ c,f a b c e := sum_comm
    _ = ∑ e,∑ a,∑ c,∑ b,f a b c e := sum_congr rfl fun e _ => sum_congr rfl fun a _ => sum_comm
    _ = ∑ e,∑ c,∑ a,∑ b,f a b c e := sum_congr rfl fun e _ => sum_comm
    _ = _ := sum_congr rfl fun e _ => sum_congr rfl fun c _ => sum_comm

theorem sum_rev3 {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (f : α → β → γ → ℝ) : ∑ a,∑ b,∑ c,f a b c=∑ c,∑ b,∑ a,f a b c := by
  calc _ = ∑ a,∑ c,∑ b,f a b c := sum_congr rfl fun a _ => sum_comm
    _ = ∑ c,∑ a,∑ b,f a b c := sum_comm
    _ = _ := sum_congr rfl fun c _ => sum_comm

theorem cube_sum {α : Type*} [Fintype α] (p : α → ℝ) (g : ℝ) :
    (∑ u,p u)^3*g=∑ u,∑ w,∑ z,p u*p w*p z*g := by
  simp only [pow_succ,pow_zero,one_mul,sum_mul,mul_sum]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-- One-leg propagation `Φ` on the three first slots. -/
def flow3 (Φ : Matrix J J ℝ) (X : SlotArray J (d+3)) : SlotArray J (d+3) := fun t =>
  ∑ z',∑ w',∑ u',Φ (t 0) u'*Φ (slotTail t 0) w'*Φ (slotTail (slotTail t) 0) z'*
    X (slotCons u' (slotCons w' (slotCons z' (slotTail (slotTail (slotTail t))))))

/-- The new-leg kernel `K(x,y)`: from momentum `i` to momentum `i'`, `(a_{i'}·Φa_i)³`. -/
def newKer (A : Matrix I I ℝ) (Φ : Matrix J J ℝ) (x y : J) : ℝ :=
  Sum.elim (fun _ => 0) (fun i' => Sum.elim (fun _ => 0) (fun i =>
    (∑ u,∑ u',energyPositionRow A i' u*Φ u u'*energyPositionRow A i u')^3) y) x

theorem ret_flow_ins (A : Matrix I I ℝ) (Φ : Matrix J J ℝ) (a : SlotArray J (d+1)) (t : Fin (d+1) → J) :
    slotReturnColumn A (flow3 Φ (slotInsert A a)) t=∑ y,newKer A Φ (t 0) y*a (slotCons y (slotTail t)) := by
  rcases h : t 0 with x|i'
  · simp [slotReturnColumn,h,newKer]
  · simp only [slotReturnColumn,h,Sum.elim_inr,newKer,slotContract,flow3,slot_head_cons,slot_tail_cons,
      slot_insert_cons,slotCubic]
    conv_rhs => rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl,Sum.elim_inr,zero_mul,sum_const_zero,zero_add]
    set e := fun i => energyPositionRow A i
    set g := fun i => a (slotCons (Sum.inr i) (slotTail t))
    set v : I → J → ℝ := fun i u => ∑ u',Φ u u'*e i u'
    have key : ∀ x x1 x2 : J,(∑ x_3,∑ x_4,∑ x_5,Φ x2 x_5*Φ x1 x_4*Φ x x_3*
        ∑ i,e i x_5*e i x_4*e i x_3*g i)=∑ i,v i x2*v i x1*v i x*g i := by
      intro x x1 x2
      have l : (∑ x_3,∑ x_4,∑ x_5,Φ x2 x_5*Φ x1 x_4*Φ x x_3*∑ i,e i x_5*e i x_4*e i x_3*g i)=
          ∑ x_3,∑ x_4,∑ x_5,∑ i,Φ x2 x_5*Φ x1 x_4*Φ x x_3*(e i x_5*e i x_4*e i x_3*g i) := by
        simp only [mul_sum]
      rw [l,sum_rev4]
      refine sum_congr rfl fun i _ => ?_
      simp only [v,sum_mul,mul_sum]
      rw [sum_rev3]
      refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    have lhs : (∑ x,∑ x_1,∑ x_2,e i' x_2*e i' x_1*e i' x*
        ∑ x_3,∑ x_4,∑ x_5,Φ x_2 x_5*Φ x_1 x_4*Φ x x_3*∑ i,e i x_5*e i x_4*e i x_3*g i)=
        ∑ i,∑ x_2,∑ x_1,∑ x,(e i' x_2*v i x_2)*(e i' x_1*v i x_1)*(e i' x*v i x)*g i := by
      simp only [key]
      simp only [mul_sum]
      rw [sum_rev4]
      refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    rw [lhs]
    refine sum_congr rfl fun i _ => ?_
    have c : (∑ u,∑ u',e i' u*Φ u u'*e i u')=∑ u,e i' u*v i u := by
      simp only [v,mul_sum,mul_assoc]
    rw [c,cube_sum]
/-- `U(t)^{⊗m}`: the same one-leg matrix on every slot. -/
def allFlow {m : ℕ} (Φ : Matrix J J ℝ) (X : SlotArray J m) : SlotArray J m :=
  Tensor.genFlow (fun _ => Φ) X

/-- The propagation of all slots but the head. -/
def tailFlow (Φ : Matrix J J ℝ) (a : SlotArray J (d+1)) : SlotArray J (d+1) := fun t =>
  ∑ σ,(∏ k,Φ (slotTail t k) (σ k))*a (slotCons (t 0) σ)

omit [Fintype I] in
theorem prod_cons3 {m : ℕ} (Φ : Matrix J J ℝ) (u w z : J) (τ : Fin m → J) (u' w' z' : J) (σ : Fin m → J) :
    (∏ k,Φ (slotCons u (slotCons w (slotCons z τ)) k) (slotCons u' (slotCons w' (slotCons z' σ)) k))=
      Φ u u'*Φ w w'*Φ z z'*∏ k,Φ (τ k) (σ k) := by
  simp only [Fin.prod_univ_succ,slotCons,Fin.cons_zero,Fin.cons_succ]; ring

omit [Fintype I] in
theorem cons_tail3 {m : ℕ} (t : Fin (m+3) → J) :
    t=slotCons (t 0) (slotCons (slotTail t 0) (slotCons (slotTail (slotTail t) 0) (slotTail (slotTail (slotTail t))))) := by
  simp only [slotCons,slotTail]
  funext k
  refine Fin.cases rfl (fun k => Fin.cases rfl (fun k => Fin.cases rfl (fun k => rfl) k) k) k

theorem all_flow_ins (A : Matrix I I ℝ) (Φ : Matrix J J ℝ) (a : SlotArray J (d+1)) :
    allFlow Φ (slotInsert A a)=flow3 Φ (slotInsert A (tailFlow Φ a)) := by
  funext t
  conv_lhs => rw [cons_tail3 t]
  set u := t 0; set w := slotTail t 0; set z := slotTail (slotTail t) 0
  set τ := slotTail (slotTail (slotTail t))
  simp only [allFlow,Tensor.genFlow,flow3]
  rw [slot_triple_sum]
  simp only [prod_cons3,slot_insert_cons,slotCubic,tailFlow,slot_head_cons,slot_tail_cons]
  have mv : ∀ F : (Fin d → J) → J → J → J → ℝ,(∑ σ,∑ z',∑ w',∑ u',F σ z' w' u')=∑ z',∑ w',∑ u',∑ σ,F σ z' w' u' := by
    intro F
    calc _ = ∑ z',∑ σ,∑ w',∑ u',F σ z' w' u' := sum_comm
      _ = ∑ z',∑ w',∑ σ,∑ u',F σ z' w' u' := sum_congr rfl fun _ _ => sum_comm
      _ = _ := sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm
  rw [mv]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  simp only [mul_sum,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-- **The return of the propagated insertion**: `Ret(U^{⊗(d+3)}Ins a)=K(t)_{head}U^{⊗d}_{tail}a`. -/
theorem ret_all_flow_ins (A : Matrix I I ℝ) (Φ : Matrix J J ℝ) (a : SlotArray J (d+1)) (t : Fin (d+1) → J) :
    slotReturnColumn A (allFlow Φ (slotInsert A a)) t=
      ∑ y,newKer A Φ (t 0) y*tailFlow Φ a (slotCons y (slotTail t)) := by
  rw [all_flow_ins,ret_flow_ins]

end SlabHeat3D
