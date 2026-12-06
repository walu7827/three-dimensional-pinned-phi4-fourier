import SlabHeat3D.Read192Local
namespace SlabHeat3D.EulerSum
open Finset Set Matrix Filter NormedSpace
open scoped Matrix Topology Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "J" => SlabCoord S

open MeasureTheory
variable {k : ℕ}
local notation "Sh" => Fin 2 → Equiv.Perm (Site n M)

def mixed192 (e : MarkLayout (k+3) (k+1)) : Prop :=
  ∃ r : Fin 2,(e (.inl r)).val<3 ∧ 3≤(e (.inl (r.succAbove 0))).val

/-- R22 after (193). The coefficient of the previous reading may depend
on the approximation. The coefficient of the full tensor is prescribed. -/
theorem reduce192 {t δ : ℝ} (ht : 0≤t) (hd : 0<δ) :
    ∃ K : ℝ,0≤K ∧ ∀ (n M : ℕ) [NeZero M] {ε : ℝ} (a : 0≤ε) (s : 3*ε<ν^4)
      {k : ℕ} (e : MarkLayout (k+3) (k+1)),mixed192 e →
      ∀ (sh : Fin 2 → Equiv.Perm (Site n M)) (c : Fin 2 → Bool)
        (X : ComplexSlots (SlabCoord (Site n M)) (k+1)) (H : ℝ),0≤H →
        let B := hartreeEnergyRoot n M p zero_le_one a s
        (∀ d (g : MarkLayout (k+1) d) u b,size193 u B 0 g b X≤H) →
        size193 sh B 0 e c (propagateSlots B t (rawRise B⁻¹ X))≤K*H+δ*layerSize X := by
  obtain ⟨R,h⟩ := replace_rise192 p ht hd
  refine ⟨localCost192 ν R,Real.sqrt_nonneg _,?_⟩
  intro n M _ ε a s k
  cases k with
  | zero =>
    rintro e ⟨r,_,old⟩
    exact False.elim (by omega)
  | succ d =>
    rintro e ⟨r,hm,old⟩ sh c X H hp B prev
    let q : Fin (d+1) := ⟨(e (.inl (r.succAbove 0))).val-3,by omega⟩
    have hq : e (.inl (r.succAbove 0))=q.succ.succ.succ := by
      apply Fin.ext; simp [q]; omega
    obtain ⟨f,hf⟩ := free_new_coordinate e
    obtain ⟨z,hz,zm,zf⟩ := remaining_new_coordinate hm hf (marked_ne_free _ _ _)
    obtain ⟨F,L,fr,lr,bf,bl,rep⟩ := h n M a s e r c
    have vp := Real.sqrt_pos_of_pos (slab_volume_pos (n:=n) (M:=M))
    have b := local_stack192 p a s hm hf hz zm zf hq sh X fr lr bf bl (mul_nonneg hp vp.le)
      (fun u v b => (div_le_iff₀ vp).mp (prev d (preceding192 q) ![u,v] ![true,b]))
    have w := (rep sh X f z hm hf hz zm zf).trans (add_le_add b le_rfl)
    refine ((div_le_iff₀ vp).mpr (w.trans_eq ?_))
    unfold layerSize
    rw [add_mul,mul_assoc,mul_assoc,div_mul_cancel₀ _ vp.ne']

theorem raw_dom192 {t : ℝ} (ht : 0≤t) (sh : Sh) (e : MarkLayout (k+3) (k+1))
    (mix : mixed192 e) (c : Fin 2 → Bool) (X : ComplexSlots J (k+1)) :
    size193 sh U 0 e c (propagateSlots U t (rawRise U⁻¹ X))≤readingScale ν ^ 5*layerSize X := by
  obtain ⟨r,hm,_⟩ := mix
  obtain ⟨f,hf⟩ := free_new_coordinate e
  obtain ⟨z,hz,zm,zf⟩ := remaining_new_coordinate hm hf (marked_ne_free _ _ _)
  have cp := (reading_scale_pos ν).le
  have b : ‖freshMatrix192 U t (c r)‖≤readingScale ν ^ 2 := by
    rw [fresh_product192,sq]
    refine (l2_opNorm_mul _ _).trans ?_
    rw [transpose_norm192]
    exact mul_le_mul (row_norm192 p a s le_rfl false) (row_norm192 p a s ht _) (norm_nonneg _) cp
  have w := (rise_stack192 p a s sh hm hf hz zm zf ht c X).trans
    (stack_length192 p a s sh hm hf hz zm zf (sq_nonneg _) cp X (array192 b)
      (array192 (row_norm192 p a s ht _)))
  unfold size193 layerSize
  rw [←mul_div_assoc]
  exact div_le_div_of_nonneg_right (w.trans_eq (by ring)) (Real.sqrt_nonneg _)

end
end SlabHeat3D.EulerSum
