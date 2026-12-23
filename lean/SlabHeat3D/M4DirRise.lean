import SlabHeat3D.SlotNorm
import Mathlib.Algebra.Order.Chebyshev

/-!
# M4: a weight on one leg through the rise (directional.tex, le:dir-face, first line)

le:dir-face: "if it is new, its position column is exponentially localized at the rise site, so
double the band and use the same bound on the momentum leg read at the previous level". On slot
arrays: a weight `ω` on one output leg of `𝖱a` is paid by weights on the legs of `a`: on an old
leg it commutes with the insertion; on a new leg it moves to the read momentum leg through the
row `A_i`, at the cost of a Schur bound for `ω(u)A_{iu}/ω'(i)`.
-/

namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {I : Type*} [Fintype I] {d : ℕ}
local notation "J" => SlabCoord I

/-- A weight on leg `r`. -/
def slotW (ω : J → ℝ) (r : Fin d) (X : SlotArray J d) : SlotArray J d := fun t => ω (t r)*X t

/-- **Symmetrization.** `‖ω_r𝒮Y‖²≤∑_{r'}‖ω_{r'}Y‖²`. -/
theorem slotW_sym (ω : J → ℝ) (r : Fin d) (Y : SlotArray J d) :
    slotSq (slotW ω r (slotSym Y)) ≤ ∑ r' : Fin d,slotSq (slotW ω r' Y) := by
  have hc : (0:ℝ)<(d.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos d
  have hcard : ((univ : Finset (Equiv.Perm (Fin d))).card:ℝ)=(d.factorial:ℝ) := by
    rw [card_univ]; exact permutation_count d
  -- pointwise Cauchy–Schwarz over the permutations
  have pt : ∀ t : Fin d → J,(slotW ω r (slotSym Y) t)^2 ≤
      (∑ p : Equiv.Perm (Fin d),(ω (t r)*Y (slotPerm p t))^2)/(d.factorial:ℝ) := by
    intro t
    have cs := sq_sum_le_card_mul_sum_sq (s:=(univ : Finset (Equiv.Perm (Fin d))))
      (f:=fun p => ω (t r)*Y (slotPerm p t))
    rw [hcard] at cs
    simp only [slotW,slotSym]
    rw [← mul_div_assoc,div_pow,div_le_div_iff₀ (by positivity) hc]
    calc (ω (t r)*∑ p,Y (slotPerm p t))^2*(d.factorial:ℝ)
        = (∑ p,ω (t r)*Y (slotPerm p t))^2*(d.factorial:ℝ) := by rw [mul_sum]
      _ ≤ ((d.factorial:ℝ)*∑ p,(ω (t r)*Y (slotPerm p t))^2)*(d.factorial:ℝ) :=
          mul_le_mul_of_nonneg_right cs hc.le
      _ = _ := by ring
  -- each permuted term is a weight on another leg
  have perm : ∀ p : Equiv.Perm (Fin d),(∑ t : Fin d → J,(ω (t r)*Y (slotPerm p t))^2)=
      slotSq (slotW ω (p.symm r) Y) := by
    intro p
    unfold slotSq slotW
    refine Fintype.sum_equiv (slotPerm p) _ _ (fun t => ?_)
    simp [slotPerm]
  have hle : ∀ p : Equiv.Perm (Fin d),slotSq (slotW ω (p.symm r) Y) ≤ ∑ r' : Fin d,slotSq (slotW ω r' Y) :=
    fun p => single_le_sum (f:=fun r' => slotSq (slotW ω r' Y)) (fun r' _ => sum_nonneg fun _ _ => sq_nonneg _)
      (mem_univ _)
  calc slotSq (slotW ω r (slotSym Y)) ≤ ∑ t : Fin d → J,(∑ p : Equiv.Perm (Fin d),(ω (t r)*Y (slotPerm p t))^2)/(d.factorial:ℝ) :=
        sum_le_sum fun t _ => pt t
    _ = (∑ p : Equiv.Perm (Fin d),∑ t : Fin d → J,(ω (t r)*Y (slotPerm p t))^2)/(d.factorial:ℝ) := by
        rw [← sum_div,sum_comm]
    _ = (∑ p : Equiv.Perm (Fin d),slotSq (slotW ω (p.symm r) Y))/(d.factorial:ℝ) := by
        simp_rw [perm]
    _ ≤ (∑ _p : Equiv.Perm (Fin d),∑ r' : Fin d,slotSq (slotW ω r' Y))/(d.factorial:ℝ) :=
        div_le_div_of_nonneg_right (sum_le_sum fun p _ => hle p) hc.le
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul,permutation_count,mul_div_cancel_left₀ _ hc.ne']

/-- **Mixed cubic column bound.** For rows `A_i,B_i` on `X` with `‖∑_iz_iA_i‖²≤L‖z‖²`,
`‖∑_iz_iB_i‖²≤L_B‖z‖²`: `∑_{u,w,z}(∑_iB_iuA_iwA_izc_i)²≤L_BL²∑c_i²`. -/
theorem mixed_cubic {X : Type*} [Fintype X] [DecidableEq I] (A B : I → X → ℝ) {L LB : ℝ} (hL : 0 ≤ L)
    (hA : ∀ z : I → ℝ,∑ w,(∑ i,A i w*z i)^2 ≤ L*∑ i,z i^2)
    (hB : ∀ z : I → ℝ,∑ w,(∑ i,B i w*z i)^2 ≤ LB*∑ i,z i^2) (c : I → ℝ) :
    ∑ u,∑ w,∑ z,(∑ i,B i u*A i w*A i z*c i)^2 ≤ LB*L^2*∑ i,c i^2 := by
  have rowA : ∀ i,∑ w,A i w^2 ≤ L := by
    intro i
    have := hA (Pi.single i 1)
    simp only [Pi.single_apply,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,if_true] at this
    simpa [ite_pow] using this
  have rowB : ∀ i,∑ w,B i w^2 ≤ LB := by
    intro i
    have := hB (Pi.single i 1)
    simp only [Pi.single_apply,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,if_true] at this
    simpa [ite_pow] using this
  have step : ∀ e : I → ℝ,∑ w,∑ z,(∑ i,A i w*A i z*e i)^2 ≤ L^2*∑ i,e i^2 := by
    intro e
    calc ∑ w,∑ z,(∑ i,A i w*A i z*e i)^2 = ∑ w,∑ z,(∑ i,A i z*(A i w*e i))^2 := by
          refine sum_congr rfl fun w _ => sum_congr rfl fun z _ => ?_
          congr 1; exact sum_congr rfl fun i _ => by ring
      _ ≤ ∑ w,L*∑ i,(A i w*e i)^2 := sum_le_sum fun w _ => hA _
      _ = L*∑ i,e i^2*∑ w,A i w^2 := by
          rw [← mul_sum,sum_comm]; congr 1
          exact sum_congr rfl fun i _ => by rw [mul_sum]; exact sum_congr rfl fun w _ => by ring
      _ ≤ L*∑ i,e i^2*L := mul_le_mul_of_nonneg_left
          (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (rowA i) (sq_nonneg _)) hL
      _ = _ := by rw [← sum_mul]; ring
  calc ∑ u,∑ w,∑ z,(∑ i,B i u*A i w*A i z*c i)^2 = ∑ u,∑ w,∑ z,(∑ i,A i w*A i z*(B i u*c i))^2 := by
        refine sum_congr rfl fun u _ => sum_congr rfl fun w _ => sum_congr rfl fun z _ => ?_
        congr 1; exact sum_congr rfl fun i _ => by ring
    _ ≤ ∑ u,L^2*∑ i,(B i u*c i)^2 := sum_le_sum fun u _ => step _
    _ = L^2*∑ i,c i^2*∑ u,B i u^2 := by
        rw [← mul_sum,sum_comm]; congr 1
        exact sum_congr rfl fun i _ => by rw [mul_sum]; exact sum_congr rfl fun w _ => by ring
    _ ≤ L^2*∑ i,c i^2*LB := mul_le_mul_of_nonneg_left
        (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (rowB i) (sq_nonneg _)) (sq_nonneg _)
    _ = _ := by rw [← sum_mul]; ring

/-- **Schur test.** If `|B_iu|≤K_iu` with row and column sums of `K` at most `S`, then
`∑_u(∑_iB_iuz_i)²≤S²∑z_i²`. -/
theorem schur_test {X : Type*} [Fintype X] (B K : I → X → ℝ) {S : ℝ} (hS0 : 0 ≤ S) (hK : ∀ i u,|B i u| ≤ K i u)
    (h1 : ∀ u,∑ i,K i u ≤ S) (h2 : ∀ i,∑ u,K i u ≤ S) (z : I → ℝ) :
    ∑ u,(∑ i,B i u*z i)^2 ≤ S^2*∑ i,z i^2 := by
  have K0 : ∀ i u,0 ≤ K i u := fun i u => (abs_nonneg _).trans (hK i u)
  have pt : ∀ u,(∑ i,B i u*z i)^2 ≤ S*∑ i,K i u*z i^2 := by
    intro u
    have h : |∑ i,B i u*z i| ≤ ∑ i,Real.sqrt (K i u)*(Real.sqrt (K i u)*|z i|) := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
      rw [abs_mul,← mul_assoc,Real.mul_self_sqrt (K0 i u)]
      exact mul_le_mul_of_nonneg_right (hK i u) (abs_nonneg _)
    have cs := sum_mul_sq_le_sq_mul_sq univ (fun i => Real.sqrt (K i u)) (fun i => Real.sqrt (K i u)*|z i|)
    have e1 : ∑ i,Real.sqrt (K i u)^2=∑ i,K i u := sum_congr rfl fun i _ => Real.sq_sqrt (K0 i u)
    have e2 : ∑ i,(Real.sqrt (K i u)*|z i|)^2=∑ i,K i u*z i^2 :=
      sum_congr rfl fun i _ => by rw [mul_pow,Real.sq_sqrt (K0 i u),sq_abs]
    rw [e1,e2] at cs
    have hS : 0 ≤ ∑ i,K i u*z i^2 := sum_nonneg fun i _ => mul_nonneg (K0 i u) (sq_nonneg _)
    calc (∑ i,B i u*z i)^2=|∑ i,B i u*z i|^2 := (sq_abs _).symm
      _ ≤ (∑ i,Real.sqrt (K i u)*(Real.sqrt (K i u)*|z i|))^2 := pow_le_pow_left₀ (abs_nonneg _) h 2
      _ ≤ (∑ i,K i u)*∑ i,K i u*z i^2 := cs
      _ ≤ S*∑ i,K i u*z i^2 := mul_le_mul_of_nonneg_right (h1 u) hS
  calc ∑ u,(∑ i,B i u*z i)^2 ≤ ∑ u,S*∑ i,K i u*z i^2 := sum_le_sum fun u _ => pt u
    _ = S*∑ i,z i^2*∑ u,K i u := by
        rw [← mul_sum,sum_comm]; congr 1
        exact sum_congr rfl fun i _ => by rw [mul_sum]; exact sum_congr rfl fun u _ => by ring
    _ ≤ S*∑ i,z i^2*S := mul_le_mul_of_nonneg_left
        (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h2 i) (sq_nonneg _)) hS0
    _ = _ := by rw [← sum_mul]; ring

/-- **Old legs.** A weight on an old output leg of the insertion is the weight on that leg of `b`. -/
theorem slotW_insert_old (ω : J → ℝ) (A : Matrix I I ℝ) (b : SlotArray J (d+1)) (k : Fin d) :
    slotW ω ⟨k.val+3,by omega⟩ (slotInsert A b)=slotInsert A (slotW ω ⟨k.val+1,by omega⟩ b) := by
  funext t
  simp only [slotW,slotInsert,slotCubic,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have : (slotCons (Sum.inr i) (slotTail (slotTail (slotTail t)))) ⟨k.val+1,by omega⟩=t ⟨k.val+3,by omega⟩ := by
    have e : (⟨k.val+1,by omega⟩ : Fin (d+1))=k.succ := rfl
    rw [e,slotCons,Fin.cons_succ]
    rfl
  rw [this]; ring

theorem sum_rot3 {X : Type*} [Fintype X] (F : X → X → X → ℝ) :
    ∑ z,∑ w,∑ u,F u w z=∑ u,∑ w,∑ z,F u w z := by
  calc ∑ z,∑ w,∑ u,F u w z=∑ z,∑ u,∑ w,F u w z := sum_congr rfl fun z _ => sum_comm
    _ = ∑ u,∑ z,∑ w,F u w z := sum_comm
    _ = ∑ u,∑ w,∑ z,F u w z := sum_congr rfl fun u _ => sum_comm

/-- The read momentum leg: `∑_i(ω'(p_i)b(p_i,s))²≤∑_a(ω'(a)b(a,s))²`. -/
theorem read_le (ω' : J → ℝ) (b : SlotArray J (d+1)) (s : Fin d → J) :
    ∑ i : I,(ω' (Sum.inr i)*b (slotCons (Sum.inr i) s))^2 ≤ ∑ a : J,(ω' a*b (slotCons a s))^2 := by
  rw [Fintype.sum_sum_type]
  exact le_add_of_nonneg_left (sum_nonneg fun _ _ => sq_nonneg _)

theorem slotSq_weight_head (ω' : J → ℝ) (b : SlotArray J (d+1)) :
    slotSq (slotW ω' 0 b)=∑ s : Fin d → J,∑ a : J,(ω' a*b (slotCons a s))^2 := by
  unfold slotSq slotW
  rw [slot_sum_tail]
  simp

/-- **New leg `0`.** With `B_iu=ω(u)A_{iu}/ω'(p_i)`: `‖ω_0(insert b)‖²≤L_BL²‖ω'_0b‖²`. -/
theorem slotW_insert_new0 [DecidableEq I] (ω ω' : J → ℝ) (hω' : ∀ a,ω' a ≠ 0) (A : Matrix I I ℝ) {L LB : ℝ}
    (hL : 0 ≤ L) (hLB : 0 ≤ LB)
    (hA : ∀ z : I → ℝ,∑ w : J,(∑ i,energyPositionRow A i w*z i)^2 ≤ L*∑ i,z i^2)
    (hB : ∀ z : I → ℝ,∑ w : J,(∑ i,(ω w*energyPositionRow A i w/ω' (Sum.inr i))*z i)^2 ≤ LB*∑ i,z i^2)
    (b : SlotArray J (d+1)) :
    slotSq (slotW ω 0 (slotInsert A b)) ≤ LB*L^2*slotSq (slotW ω' 0 b) := by
  rw [slotSq_weight_head ω' b]
  have hl : slotSq (slotW ω 0 (slotInsert A b))=∑ t : Fin (d+3) → J,(ω (t 0)*slotInsert A b t)^2 := rfl
  rw [hl,slot_triple_sum,mul_sum]
  refine sum_le_sum fun s _ => ?_
  simp only [slot_insert_cons,slot_head_cons]
  have e : ∀ u w z : J,ω u*slotCubic A b u w z s=
      ∑ i,(ω u*energyPositionRow A i u/ω' (Sum.inr i))*energyPositionRow A i w*energyPositionRow A i z*
        (ω' (Sum.inr i)*b (slotCons (Sum.inr i) s)) := by
    intro u w z
    simp only [slotCubic,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    field_simp [hω' (Sum.inr i)]
  simp_rw [e]
  rw [sum_rot3 (fun u w z => (∑ i,(ω u*energyPositionRow A i u/ω' (Sum.inr i))*energyPositionRow A i w*
        energyPositionRow A i z*(ω' (Sum.inr i)*b (slotCons (Sum.inr i) s)))^2)]
  refine (mixed_cubic (fun i w => energyPositionRow A i w) (fun i u => ω u*energyPositionRow A i u/ω' (Sum.inr i))
    hL hA hB _).trans ?_
  exact mul_le_mul_of_nonneg_left (read_le ω' b s) (mul_nonneg hLB (sq_nonneg _))

/-- **New leg `1`.** -/
theorem slotW_insert_new1 [DecidableEq I] (ω ω' : J → ℝ) (hω' : ∀ a,ω' a ≠ 0) (A : Matrix I I ℝ) {L LB : ℝ}
    (hL : 0 ≤ L) (hLB : 0 ≤ LB)
    (hA : ∀ z : I → ℝ,∑ w : J,(∑ i,energyPositionRow A i w*z i)^2 ≤ L*∑ i,z i^2)
    (hB : ∀ z : I → ℝ,∑ w : J,(∑ i,(ω w*energyPositionRow A i w/ω' (Sum.inr i))*z i)^2 ≤ LB*∑ i,z i^2)
    (b : SlotArray J (d+1)) :
    slotSq (slotW ω 1 (slotInsert A b)) ≤ LB*L^2*slotSq (slotW ω' 0 b) := by
  rw [slotSq_weight_head ω' b]
  have hl : slotSq (slotW ω 1 (slotInsert A b))=∑ t : Fin (d+3) → J,(ω (t 1)*slotInsert A b t)^2 := rfl
  rw [hl,slot_triple_sum,mul_sum]
  refine sum_le_sum fun s _ => ?_
  simp only [slot_insert_cons]
  have hw : ∀ u w z : J,(slotCons u (slotCons w (slotCons z s)) : Fin (d+3) → J) 1=w := fun u w z => rfl
  simp only [hw]
  have e : ∀ u w z : J,ω w*slotCubic A b u w z s=
      ∑ i,(ω w*energyPositionRow A i w/ω' (Sum.inr i))*energyPositionRow A i u*energyPositionRow A i z*
        (ω' (Sum.inr i)*b (slotCons (Sum.inr i) s)) := by
    intro u w z
    simp only [slotCubic,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    field_simp [hω' (Sum.inr i)]
  simp_rw [e]
  set G : J → J → J → ℝ := fun u w z => (∑ i,(ω u*energyPositionRow A i u/ω' (Sum.inr i))*energyPositionRow A i w*
        energyPositionRow A i z*(ω' (Sum.inr i)*b (slotCons (Sum.inr i) s)))^2 with hG
  have hr : ∑ z,∑ w,∑ u,G w u z=∑ u,∑ w,∑ z,G u w z := by
    rw [sum_rot3 (fun u w z => G w u z),sum_comm]
  rw [show (∑ z : J,∑ w : J,∑ u : J,(∑ i,(ω w*energyPositionRow A i w/ω' (Sum.inr i))*energyPositionRow A i u*
        energyPositionRow A i z*(ω' (Sum.inr i)*b (slotCons (Sum.inr i) s)))^2)=∑ z,∑ w,∑ u,G w u z from rfl,hr]
  refine (mixed_cubic (fun i w => energyPositionRow A i w) (fun i u => ω u*energyPositionRow A i u/ω' (Sum.inr i))
    hL hA hB _).trans ?_
  exact mul_le_mul_of_nonneg_left (read_le ω' b s) (mul_nonneg hLB (sq_nonneg _))

/-- **New leg `2`.** -/
theorem slotW_insert_new2 [DecidableEq I] (ω ω' : J → ℝ) (hω' : ∀ a,ω' a ≠ 0) (A : Matrix I I ℝ) {L LB : ℝ}
    (hL : 0 ≤ L) (hLB : 0 ≤ LB)
    (hA : ∀ z : I → ℝ,∑ w : J,(∑ i,energyPositionRow A i w*z i)^2 ≤ L*∑ i,z i^2)
    (hB : ∀ z : I → ℝ,∑ w : J,(∑ i,(ω w*energyPositionRow A i w/ω' (Sum.inr i))*z i)^2 ≤ LB*∑ i,z i^2)
    (b : SlotArray J (d+1)) :
    slotSq (slotW ω 2 (slotInsert A b)) ≤ LB*L^2*slotSq (slotW ω' 0 b) := by
  rw [slotSq_weight_head ω' b]
  have hl : slotSq (slotW ω 2 (slotInsert A b))=∑ t : Fin (d+3) → J,(ω (t 2)*slotInsert A b t)^2 := rfl
  rw [hl,slot_triple_sum,mul_sum]
  refine sum_le_sum fun s _ => ?_
  simp only [slot_insert_cons]
  have hw : ∀ u w z : J,(slotCons u (slotCons w (slotCons z s)) : Fin (d+3) → J) 2=z := fun u w z => rfl
  simp only [hw]
  have e : ∀ u w z : J,ω z*slotCubic A b u w z s=
      ∑ i,(ω z*energyPositionRow A i z/ω' (Sum.inr i))*energyPositionRow A i u*energyPositionRow A i w*
        (ω' (Sum.inr i)*b (slotCons (Sum.inr i) s)) := by
    intro u w z
    simp only [slotCubic,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    field_simp [hω' (Sum.inr i)]
  simp_rw [e]
  set G : J → J → J → ℝ := fun u w z => (∑ i,(ω u*energyPositionRow A i u/ω' (Sum.inr i))*energyPositionRow A i w*
        energyPositionRow A i z*(ω' (Sum.inr i)*b (slotCons (Sum.inr i) s)))^2 with hG
  have hr : ∑ z,∑ w,∑ u,G z u w=∑ u,∑ w,∑ z,G u w z :=
    sum_congr rfl fun z _ => sum_comm
  rw [show (∑ z : J,∑ w : J,∑ u : J,(∑ i,(ω z*energyPositionRow A i z/ω' (Sum.inr i))*energyPositionRow A i u*
        energyPositionRow A i w*(ω' (Sum.inr i)*b (slotCons (Sum.inr i) s)))^2)=∑ z,∑ w,∑ u,G z u w from rfl,hr]
  refine (mixed_cubic (fun i w => energyPositionRow A i w) (fun i u => ω u*energyPositionRow A i u/ω' (Sum.inr i))
    hL hA hB _).trans ?_
  exact mul_le_mul_of_nonneg_left (read_le ω' b s) (mul_nonneg hLB (sq_nonneg _))

theorem row_hA (A : Matrix I I ℝ) {L : ℝ} (hA : ∀ z : I → ℝ,(∑ i,((Aᵀ *ᵥ z) i)^2) ≤ L*∑ i,z i^2) :
    ∀ z : I → ℝ,∑ w : J,(∑ i,energyPositionRow A i w*z i)^2 ≤ L*∑ i,z i^2 := by
  intro z
  rw [Fintype.sum_sum_type]
  simp only [energyPositionRow,Sum.elim_inl,Sum.elim_inr,zero_mul,sum_const_zero,ne_eq,
    OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,add_zero]
  refine le_of_eq_of_le (sum_congr rfl fun k _ => ?_) (hA z)
  simp [mulVec,dotProduct,transpose_apply]

theorem slotW_mono (ω ω' : J → ℝ) (h : ∀ a,ω a^2 ≤ ω' a^2) (r : Fin d) (X : SlotArray J d) :
    slotSq (slotW ω r X) ≤ slotSq (slotW ω' r X) :=
  sum_le_sum fun t _ => by simp only [slotW,mul_pow]; exact mul_le_mul_of_nonneg_right (h _) (sq_nonneg _)

/-- **A weight on one output leg of the rise.** With `ω²≤ω'²` and the Schur bound `L_B` for
`ω(u)A_{iu}/ω'(p_i)`: `‖ω_r𝖱a‖²≤(d+1)²(3L_BL²+dL³)∑_{r'}‖ω'_{r'}a‖²`. -/
theorem slotW_raise [DecidableEq I] [Nonempty I] (ω ω' : J → ℝ) (hω' : ∀ a,ω' a ≠ 0)
    (hωω : ∀ a,ω a^2 ≤ ω' a^2) (A : Matrix I I ℝ) {L LB : ℝ} (hL : 0 ≤ L) (hLB : 0 ≤ LB)
    (hA : ∀ z : I → ℝ,(∑ i,((Aᵀ *ᵥ z) i)^2) ≤ L*∑ i,z i^2)
    (hB : ∀ z : I → ℝ,∑ w : J,(∑ i,(ω w*energyPositionRow A i w/ω' (Sum.inr i))*z i)^2 ≤ LB*∑ i,z i^2)
    (a : SlotArray J (d+1)) (r : Fin (d+3)) :
    slotSq (slotW ω r (slotRaise A a)) ≤
      ((d:ℝ)+1)^2*(3*(LB*L^2)+d*L^3)*∑ r' : Fin (d+1),slotSq (slotW ω' r' a) := by
  have hA' := row_hA A hA
  set T := ∑ r' : Fin (d+1),slotSq (slotW ω' r' a)
  have hT : 0 ≤ T := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  -- remove the factor `-(d+1)`
  have e : slotSq (slotW ω r (slotRaise A a))=((d:ℝ)+1)^2*slotSq (slotW ω r (slotSym (slotInsert A (slotSym a)))) := by
    unfold slotSq slotW slotRaise
    rw [mul_sum]; refine sum_congr rfl fun t _ => by ring
  rw [e,mul_assoc]
  refine mul_le_mul_of_nonneg_left ((slotW_sym ω r _).trans ?_) (sq_nonneg _)
  -- each output leg
  have new : ∀ q : Fin (d+3),q.val<3 → slotSq (slotW ω q (slotInsert A (slotSym a))) ≤ LB*L^2*T := by
    intro q hq
    have h0 : slotSq (slotW ω q (slotInsert A (slotSym a))) ≤ LB*L^2*slotSq (slotW ω' 0 (slotSym a)) := by
      rcases (by omega : q.val=0 ∨ q.val=1 ∨ q.val=2) with h | h | h
      · have : q=0 := Fin.ext h
        subst this; exact slotW_insert_new0 ω ω' hω' A hL hLB hA' hB _
      · have : q=1 := Fin.ext (by simp [h])
        subst this; exact slotW_insert_new1 ω ω' hω' A hL hLB hA' hB _
      · have : q=2 := Fin.ext (by rw [h]; exact (Nat.mod_eq_of_lt (by omega)).symm)
        subst this; exact slotW_insert_new2 ω ω' hω' A hL hLB hA' hB _
    exact h0.trans (mul_le_mul_of_nonneg_left (slotW_sym ω' 0 a) (by positivity))
  have old : ∀ k : Fin d,slotSq (slotW ω ⟨k.val+3,by omega⟩ (slotInsert A (slotSym a))) ≤ L^3*T := by
    intro k
    rw [slotW_insert_old]
    exact (slot_insert_bound A hL hA _).trans (mul_le_mul_of_nonneg_left
      ((slotW_mono ω ω' hωω _ _).trans (slotW_sym ω' _ a)) (by positivity))
  -- split the legs `Fin (d+3)` into the three new ones and the old ones
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ]
  have e1 : ((0 : Fin (d+2)).succ : Fin (d+3))=1 := rfl
  have e2 : ((0 : Fin (d+1)).succ.succ : Fin (d+3))=2 := Fin.ext (by simp)
  have n0 := new 0 (by simp)
  have n1 := new 1 (by simp)
  have h2v : ((2 : Fin (d+3)).val)=2 := by
    rw [e2.symm]; simp
  have n2 := new 2 (by rw [h2v]; omega)
  have eo : ∀ k : Fin d,(k.succ.succ.succ : Fin (d+3))=⟨k.val+3,by omega⟩ := fun k => Fin.ext (by simp)
  rw [e1,e2]
  simp_rw [eo]
  have ho : ∑ k : Fin d,slotSq (slotW ω ⟨k.val+3,by omega⟩ (slotInsert A (slotSym a))) ≤ d*(L^3*T) := by
    refine (sum_le_sum fun k _ => old k).trans ?_
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  nlinarith
