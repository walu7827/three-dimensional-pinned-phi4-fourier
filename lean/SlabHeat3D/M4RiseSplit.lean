import SlabHeat3D.M4ReadFour
import SlabHeat3D.M4Descent

/-!
# M4: the rise of le:gr-weak as a sum of insertions `E_J`

growing.tex, proof of le:gr-weak: "the rise with (ii) or (iv) according as
`I` meets its three new legs or not". The rise `𝖱a` of a symmetric slot
array is the symmetrization of the insertion of three equal-site position
columns; averaging over the permutations `σ` of the slots, each term inserts
the columns at the slots `σ0,σ1,σ2` (an `E_J` of M4ReadFour, `insJ`) into the
tensor `riseTen a σ` that carries `a` on the remaining slots:
`𝖱a=-(d+1)/(d+3)!∑_σE_{σ(0,1,2)}riseTen a σ` (`rise_split`), with
`∑_l‖riseTen a σ l‖²≤‖a‖²` (`riseTen_norm`).
-/

namespace SlabHeat3D
open Finset Function Tensor
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {I : Type*} [Fintype I] [DecidableEq I] {d : ℕ}
local notation "J" => SlabCoord I

/-- The slots `σ0,σ1,σ2` of the three new legs. -/
def riseSlots (σ : Equiv.Perm (Fin (d+3))) : Fin 3 → Fin (d+3) := fun k => σ ⟨k,by omega⟩

/-- The remaining slots `σ(m+3)`. -/
def riseRest (σ : Equiv.Perm (Fin (d+3))) (m : Fin d) : Fin (d+3) := σ ⟨m+3,by omega⟩

/-- `a` on the remaining slots, with the momentum slot of site `l`; the new
slots carry the reference label `dd`. -/
def riseTen (a : SlotArray J (d+1)) (σ : Equiv.Perm (Fin (d+3))) (dd : J) (l : I) : Ten J (d+3) :=
  WithLp.toLp 2 fun t => if (∀ k : Fin 3,t (riseSlots σ k)=dd) then
    a (slotCons (.inr l) (fun m => t (riseRest σ m))) else 0

theorem legOp_colMat_apply {j : ℕ} (dd : J) (v : J → ℝ) (r : Fin j) (K : Ten J j) (t : Fin j → J) :
    (legOp (colMat dd v) r K).ofLp t=v (t r)*K.ofLp (update t r dd) := by
  simp only [legOp_apply,colMat,Matrix.of_apply,ite_mul,zero_mul,sum_ite_eq',mem_univ,if_true]

theorem riseSlots_ne (σ : Equiv.Perm (Fin (d+3))) {k k' : Fin 3} (h : k ≠ k') :
    riseSlots σ k ≠ riseSlots σ k' := fun e => h (by
  have := σ.injective e; simp only [Fin.mk.injEq] at this; exact Fin.ext this)

theorem rest_ne_slots (σ : Equiv.Perm (Fin (d+3))) (m : Fin d) (k : Fin 3) :
    riseRest σ m ≠ riseSlots σ k := fun e => by
  have := σ.injective e; simp only [Fin.mk.injEq] at this; omega

theorem slotInsert_apply (A : Matrix I I ℝ) (a : SlotArray J (d+1)) (t : Fin (d+3) → J) :
    slotInsert A a t=slotCubic A a (t 0) (t 1) (t 2) (fun m => t ⟨m+3,by omega⟩) := by
  simp only [slotInsert,slotTail]
  congr 1

/-- **One insertion term**: `E_{σ(0,1,2)}riseTen a σ=slotInsert A a∘σ`. -/
theorem insJ_rise (A : Matrix I I ℝ) (a : SlotArray J (d+1)) (σ : Equiv.Perm (Fin (d+3))) (dd : J)
    (t : Fin (d+3) → J) :
    (insJ (riseSlots σ) dd (fun _ l => energyPositionRow A l) (riseTen a σ dd)).ofLp t=
      slotInsert A a (slotPerm σ t) := by
  have n01 := riseSlots_ne σ (show (0:Fin 3) ≠ 1 by decide)
  have n02 := riseSlots_ne σ (show (0:Fin 3) ≠ 2 by decide)
  have n12 := riseSlots_ne σ (show (1:Fin 3) ≠ 2 by decide)
  simp only [insJ,WithLp.ofLp_sum,Finset.sum_apply,legOp_colMat_apply]
  rw [slotInsert_apply]
  simp only [slotCubic]
  refine sum_congr rfl fun l _ => ?_
  set t3 := update (update (update t (riseSlots σ 2) dd) (riseSlots σ 1) dd) (riseSlots σ 0) dd
  have h3 : ∀ k,t3 (riseSlots σ k)=dd := by
    intro k; fin_cases k
    · simp [t3]
    · simp [t3,update_of_ne n01.symm]
    · simp [t3,update_of_ne n02.symm,update_of_ne n12.symm]
  have hr : ∀ m,t3 (riseRest σ m)=t (riseRest σ m) := by
    intro m
    simp only [t3]
    rw [update_of_ne (rest_ne_slots σ m 0),update_of_ne (rest_ne_slots σ m 1),
      update_of_ne (rest_ne_slots σ m 2)]
  have e1 : update t (riseSlots σ 2) dd (riseSlots σ 1)=t (riseSlots σ 1) := update_of_ne n12 _ _
  have e0 : update (update t (riseSlots σ 2) dd) (riseSlots σ 1) dd (riseSlots σ 0)=t (riseSlots σ 0) := by
    rw [update_of_ne n01,update_of_ne n02]
  simp only [riseTen,e1,e0]
  change _*(_*(_*(if (∀ k : Fin 3,t3 (riseSlots σ k)=dd) then _ else 0)))=_
  rw [if_pos h3]
  simp only [hr]
  have s0 : slotPerm σ t 0=t (riseSlots σ 0) := rfl
  have s1 : slotPerm σ t 1=t (riseSlots σ 1) := rfl
  have s2 : slotPerm σ t 2=t (riseSlots σ 2) := rfl
  have sr : (fun m : Fin d => slotPerm σ t ⟨m+3,by omega⟩)=fun m => t (riseRest σ m) := rfl
  rw [s0,s1,s2,sr]
  ring

/-- **The rise as an average of insertions.** -/
theorem rise_split (A : Matrix I I ℝ) {a : SlotArray J (d+1)} (ha : SlotSymmetric a) (dd : J) :
    (WithLp.toLp 2 (slotRaise A a) : Ten J (d+3))=
      (-((d:ℝ)+1)/((d+3).factorial:ℝ)) • ∑ σ : Equiv.Perm (Fin (d+3)),
        insJ (riseSlots σ) dd (fun _ l => energyPositionRow A l) (riseTen a σ dd) := by
  ext t
  simp only [PiLp.smul_apply,WithLp.ofLp_sum,Finset.sum_apply,insJ_rise,smul_eq_mul]
  simp only [slotRaise,slot_sym_fixed ha,slotSym]
  ring

/-- **`∑_l‖riseTen a σ l‖²≤‖a‖²`.** -/
theorem riseTen_norm (a : SlotArray J (d+1)) (σ : Equiv.Perm (Fin (d+3))) (dd : J) :
    ∑ l,‖riseTen a σ dd l‖^2 ≤ ‖(WithLp.toLp 2 a : Ten J (d+1))‖^2 := by
  have e : ∀ l,‖riseTen a σ dd l‖^2=∑ u : Fin d → J,a (slotCons (.inr l) u)^2 := by
    intro l
    rw [riseTen,norm_toLp_sq,← (slotPerm σ.symm).sum_comp,slot_triple_sum]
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
    refine sum_congr rfl fun u _ => ?_
    have cond : ∀ x y w : J,(∀ k : Fin 3,slotCons x (slotCons y (slotCons w u)) ⟨k,by omega⟩=dd) ↔
        (x=dd ∧ y=dd ∧ w=dd) := by
      intro x y w
      constructor
      · intro h; exact ⟨h 0,h 1,h 2⟩
      · rintro ⟨rfl,rfl,rfl⟩ k; fin_cases k <;> rfl
    simp only [hp,hq,cond,ite_and,ite_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow]
    simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true]
  simp only [e]
  rw [norm_toLp_sq,slot_sum_tail,sum_comm]
  refine sum_le_sum fun u _ => ?_
  rw [Fintype.sum_sum_type (f:=fun c => a (slotCons c u)^2)]
  have : 0 ≤ ∑ c : I,a (slotCons (.inl c) u)^2 := sum_nonneg fun _ _ => sq_nonneg _
  linarith

end

end SlabHeat3D
