import SlabHeat3D.Band204Limit
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate Topology Interval SchwartzMap FourierTransform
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
variable (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)

variable {α δ : ℝ}
local notation "F" => fun n V (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) l η => totalInput V (wrappedWindow g n) (α*ε n^2) δ B η β l

local notation "K₀" => fun n s β l η j => Subtype.val (slabV195 (W n s) B (η/n) (halfSlots (F n (W n s) β l η)) j)

/-- The band acts on exactly the marked site, in either coordinate. -/
theorem band_entry204 {n M k : ℕ} [NeZero M] (d : ℕ) (h : Fin (k+1))
    (x : ComplexSlots (SlabCoord (Site n M)) (k+1)) (v : Fin (k+1) → SlabCoord (Site n M)) :
    leg194 (band204 d) h x v =
      if endDepth (Sum.elim Prod.fst Prod.fst (v h))≤d then x v else 0 := by
  have e (i j : SlabCoord (Site n M)) :
      band204 d i j = if i=j then
        (if endDepth (Sum.elim Prod.fst Prod.fst i)≤d then 1 else 0) else 0 := by
    cases i <;> cases j <;> simp [band204,mask204,Matrix.diagonal_apply]
  unfold leg194
  rw [sum_eq_single (v h)]
  · rw [e,if_pos rfl,Function.update_eq_self]
    split <;> simp
  · exact fun i _ ne => by rw [e,if_neg (Ne.symm ne)]; simp
  · simp

include scale hd aspect hg in
/-- R23 (204) for each input of (111) before restoring the clocks.
Both faces and both energy coordinates are projected in the marked slot. -/
theorem r23_204 (hb : 0<B) (u : FixedProduct (ℓ*B)) (j d : ℕ)
    (η : ℝ) {r : ℝ} (hr : 0<r) :
    ∀ᶠ n in atTop,∃ s : 3*ε n<ν^4,∀ h : Fin (layerPred j+3),
      let A := W n s
      let V := fun f => (slabV195 A B (η/n) (halfSlots f) j).val
      let e := fun x => layerSize (leg194 (band204 d) h x)
      e (V (faceHessian A (η/n)))<r ∧
      e (V (productInput A (wrappedWindow g n) B η u))<r := by
  obtain ⟨C,_,_,_,q⟩ := r23_201 p a scale hd aspect g hg hb u j
  filter_upwards [q,uniform204 p η C d hr] with n z e
  obtain ⟨s,b⟩ := z
  exact ⟨s,fun h => ⟨e _ (a n) s _ h _ (b η).2.1,e _ (a n) s _ h _ (b η).2.2⟩⟩

include scale hd aspect hg in
/-- The same fixed-band limit on the full input with the original weights.
The frequency is fixed, as in the pointwise step of (205) and (207). -/
theorem r23_204_total (ha : 0<α) (d : 0<δ) (hB : δ≤B)
    (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) (l : List (FixedProduct (ℓ*B))) (j width : ℕ)
    (η : ℝ) {r : ℝ} (hr : 0<r) :
    ∀ᶠ n in atTop,∃ s : 3*ε n<ν^4,∀ h : Fin (layerPred j+3),
      layerSize (leg194 (band204 width) h (K₀ n s β l η j))<r := by
  obtain ⟨b,_,_,_,_,q⟩ := r23_201_total p a scale hd aspect g hg ha d hB β l j
  filter_upwards [q,uniform204 p η (b η) width hr] with n z e
  obtain ⟨s,w⟩ := z
  exact ⟨s,fun h => e _ (a n) s _ h _ (w η).2⟩

end
end SlabHeat3D.EulerSum
