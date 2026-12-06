import SlabHeat3D.Near196Term
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192

variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
variable {ν ℓ : ℝ} (p : 0<ν) {ε : ℕ → ℝ} (a : ∀ n,0≤ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
local notation "W" => fun n (s : 3*ε n<ν^4) => hartreeEnergyRoot n (m n) p zero_le_one (a n) s
variable {B : ℝ}
variable {D : ℝ} (hd : 0≤D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤D*m n)
variable {k : ℕ}
local notation "Iₙ" => fun n => Site n (m n)
local notation "Jₙ" => fun n => SlabCoord (Iₙ n)

include scale hd aspect in
theorem point196 (hb : 0≤B) (η : ℝ) {t : ℝ} (ht : 0≤t)
    (K : ∀ n,3*ε n<ν^4 → ComplexSlots (SlabCoord (Site n (m n))) (k+1))
    {T : ℝ} (tp : 0≤T) (mass : ∀ᶠ n in atTop,∀ s,layerSize (K n s)≤T)
    (σ : Equiv.Perm (Fin (k+3))) (e : LegPair (k+3)) (h : latest196 σ e) :
    Tendsto (fun n => if s : 3*ε n<ν^4 then
      let V := W n s
      term196 p (a n) s B η σ e (propagateSlots V t (-rawRise V⁻¹ (K n s))) else 0)
      atTop (𝓝 0) := by
  let H := fun n s i => propagateSlots (W n s) t (complexMomentumSlice (K n s) i)
  have bound : ∀ᶠ n in atTop,∀ s,stack194 (fun i => layerSize (H n s i))≤T := by
    filter_upwards [mass] with n u
    intro s
    refine le_trans ?_ (u s)
    apply (sq_le_sq₀ (stack_pos194 _) (layer_size_nonneg _)).mp
    rw [stack_layer194,layerSize,div_pow,c_length_sq,Real.sq_sqrt slab_volume_pos.le]
    exact div_le_div_of_nonneg_right ((sum_le_sum fun i _ =>
      propagate_contract p zero_le_one (a n) s ht (complexMomentumSlice (K n s) i)).trans
      (slice_mass_le _)) slab_volume_pos.le
  have g (b c : Bool) := contact_limit196 p a scale hd aspect hb η ht b c H tp bound
  have z := (g true false).add (g false true)
  rw [add_zero] at z
  refine z.congr' ?_
  filter_upwards [board196 (m:=m) p a scale hb η (k+2)] with n u
  obtain ⟨s,f,w⟩ := u
  let V := W n s
  obtain ⟨τ,q⟩ := marked_pair196 p (a n) s t (K n s) σ e h
  have perm (X : ComplexSlots (Jₙ n) (k+3)) : f (X ∘ slotPerm τ)=f X := by
    rw [←(w _).1,←(w X).1,bracket196,bracket196,sym_slots_permute]
  simp only [dif_pos s,term196,fun X => (w X).1]
  have neg : propagateSlots V t (-rawRise V⁻¹ (K n s))= -propagateSlots V t (rawRise V⁻¹ (K n s)) := by
    simpa using propagate_smul_slots V t (rawRise V⁻¹ (K n s)) (-1:ℂ)
  rw [neg]
  change f (propagated196 V t (K n s) true false)+f (propagated196 V t (K n s) false true)=
    f (markMap196 V e (-permMap196 σ (propagateSlots V t (rawRise V⁻¹ (K n s)))))
  rw [map_neg,show markMap196 V e (permMap196 σ (propagateSlots V t (rawRise V⁻¹ (K n s))))=_ from q,
    map_neg,map_sub,map_neg,perm,perm]
  abel

end
end SlabHeat3D.EulerSum
