import SlabHeat3D.Near196Limit
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192

variable {n M k : ℕ} [NeZero M] {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "J" => SlabCoord (Site n M)
local notation "X" => ComplexSlots J k

local notation "P" => Equiv.Perm (Fin (k+3))

def latest196 (σ : P) (e : LegPair (k+3)) : Prop :=
  ∀ r : Fin 2,(σ.symm (pairLayout e (.inl r))).val<3

private theorem order196 {i j z : Fin (k+3)} (hi : i.val<3) (hj : j.val<3)
    (hz : z.val<3) (ij : i≠j) (zi : z≠i) (zj : z≠j) :
    ∃ τ : P,τ 0=i ∧ τ (0 : Fin (k+2)).succ=j ∧ τ (0 : Fin (k+1)).succ.succ=z ∧
      ∀ h : Fin k,τ h.succ.succ.succ=h.succ.succ.succ := by
  let f := fun x : Fin (k+3) => if x.val=0 then i else if x.val=1 then j else if x.val=2 then z else x
  have inj : Function.Injective f := by
    intro x y eq
    unfold f at eq
    split_ifs at eq <;> omega
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj),rfl,rfl,rfl,fun h => ?_⟩
  change f h.succ.succ.succ=_
  unfold f
  split_ifs <;> simp_all only [Fin.val_succ] <;> omega

omit [NeZero M] in
private theorem unchanged196 (e : LegPair (k+3)) (v : Fin (k+3) → J) (w : Fin 2 → J)
    (h : Fin (k+3)) (a : ∀ r,h≠pairLayout e (.inl r)) :
    fillLegs e w (v ∘ restLegs e) h=v h := by
  obtain ⟨x,rfl⟩ := (pairLayout e).surjective h
  cases x with
  | inl r => exact False.elim (a r rfl)
  | inr r => exact congrFun (fill_rest e w (v ∘ restLegs e)) r

omit [NeZero M] in
/-- Reorder the two marked new positions and the third new position.
The permutation works for every site, component and tail simultaneously. -/
theorem labels196 (σ : P) (e : LegPair (k+3)) (h : latest196 σ e) :
    ∃ τ : P,∀ (v : Fin (k+3) → J),
      slotPerm τ v 0=v (pairLayout e (.inl 0)) ∧
      slotTail (slotPerm τ v) 0=v (pairLayout e (.inl 1)) ∧
      ∀ (x y : J) (b : J → ℝ) (H : X),
        attachThree b H (slotPerm σ (fillLegs e ![x,y] (v ∘ restLegs e)))=
          (b x:ℂ)*b y*attachLeg b H (slotTail (slotTail (slotPerm τ v))) := by
  let i := σ.symm (pairLayout e (.inl 0))
  let j := σ.symm (pairLayout e (.inl 1))
  have ne : i≠j := σ.symm.injective.ne ((pairLayout e).injective.ne (by simp))
  obtain ⟨z,hz,zi,zj⟩ := remaining_new_coordinate (h 0) (h 1) ne
  obtain ⟨q,qi,qj,qz,qt⟩ := order196 (h 0) (h 1) hz ne zi zj
  refine ⟨q.trans σ,fun v => ⟨congrArg v ((congrArg σ qi).trans (σ.apply_symm_apply _)),
    congrArg v ((congrArg σ qj).trans (σ.apply_symm_apply _)),?_⟩⟩
  intro x y b H
  let w := fillLegs e ![x,y] (v ∘ restLegs e)
  have first (r : Fin 2) : slotPerm σ w (σ.symm (pairLayout e (.inl r)))= ![x,y] r := by
    change w (σ (σ.symm _))=_
    rw [σ.apply_symm_apply]
    exact fill_chosen e _ _ r
  have same (u : Fin (k+3)) (ui : u≠i) (uj : u≠j) : slotPerm σ w u=v (σ u) := by
    apply unchanged196
    intro r eq
    have g := (σ.eq_symm_apply).mpr eq
    fin_cases r
    · exact ui g
    · exact uj g
  have rest : remainingSlots z (slotPerm σ w)=slotTail (slotTail (slotPerm (q.trans σ) v)) := by
    funext l
    cases l using Fin.cases with
    | zero =>
      change slotPerm σ w z=v (σ (q _))
      rw [qz,same z zi zj]
    | succ l =>
      change slotPerm σ w l.succ.succ.succ=v (σ (q l.succ.succ.succ))
      rw [qt]
      have hi : i.val<3 := h 0
      have hj : j.val<3 := h 1
      have e : l.succ.succ.succ.val=l.val+3 := rfl
      apply same <;> omega
  rw [split_new_positions (h 0) (h 1) hz ne zi zj,first,first,rest]
  rfl

end
end SlabHeat3D.EulerSum
