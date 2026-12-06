import SlabHeat3D.Down195Layer
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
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

include scale hd aspect hg in
/-- Reassemble the labelled estimates at zero displacement. All pairs
are needed here, including two new legs. The factor n^(-1/2) suffices
for the Gram corrections on both sides of (195). -/
theorem frequency195 (ha : 0<α) (d : 0<δ) (hB : δ≤B)
    (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) (l : List (FixedProduct (ℓ*B))) (j : ℕ) :
    ∃ b : ℝ → ℝ,Integrable b ∧ (∀ η,0≤b η) ∧
      ∀ᶠ n in atTop,∃ s : 3*ε n<ν^4,∀ η : ℝ,
        let V := W n s
        let K := slabV195 V B (η/n) (halfSlots (F n V β l η)) j
        layerSize K.val≤b η ∧ pairAtZero V⁻¹ K.val≤(Real.sqrt n)⁻¹*b η := by
  obtain ⟨q,iq,u⟩ := r22_191_size p a scale hd aspect g hg ha d hB β l j
  obtain ⟨b,ib,bp,v⟩ := r22_193 p a scale hd aspect g hg ha d hB β l j
  let N : ℝ := Fintype.card (Path191 (j+1))
  have np : 0≤N := by unfold N; positivity
  refine ⟨fun η => N*(‖q η‖+b η),(iq.norm.add ib).const_mul _,
    fun η => mul_nonneg np (add_nonneg (norm_nonneg _) (bp η)),?_⟩
  filter_upwards [u,v,eventually_gt_atTop 0] with n t h hn
  obtain ⟨s,r⟩ := h
  refine ⟨s,fun η => ⟨?_,?_⟩⟩
  · apply layer195
    intro i
    exact (le_add_of_nonneg_left (layer_size_nonneg _)).trans
      ((t s η i).trans ((le_abs_self _).trans (le_add_of_nonneg_right (bp η))))
  have sn : 0<Real.sqrt n := Real.sqrt_pos_of_pos (by positivity)
  rw [mul_left_comm (Real.sqrt n)⁻¹ N]
  apply pairs195 _ _ _ _ _ (mul_nonneg (inv_nonneg.mpr sn.le)
    (add_nonneg (norm_nonneg _) (bp η)))
  intro i e c
  rw [le_inv_mul_iff₀ sn]
  have a₀ := (r η i e c (0,0,0)).1 0 le_rfl (by
    rw [add_zero]; exact elapsed193_le (d.trans_le hB) n _)
  exact le_trans (by simpa [delay193] using a₀ :
    _≤b η) (le_add_of_nonneg_left (norm_nonneg _))

end
end SlabHeat3D.EulerSum
