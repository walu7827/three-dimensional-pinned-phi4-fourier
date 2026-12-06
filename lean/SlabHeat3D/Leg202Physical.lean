import SlabHeat3D.Leg202Short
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

include scale hd aspect hg in
/-- R23 (202), prior to restoring the two clock weights. Time and
the chosen slot may both vary with n inside the displayed quantifiers. -/
theorem r23_202 (hb : 0<B) (u : FixedProduct (ℓ*B)) (j : ℕ)
    (η R : ℝ) {r : ℝ} (hr : 0<r) :
    ∀ᶠ n in atTop,∃ s : 3*ε n<ν^4,∀ t ∈ Icc (0:ℝ) R,∀ h : Fin (layerPred j+3),
      let A := W n s
      let V := fun f => (slabV195 A B (η/n) (halfSlots f) j).val
      let e := fun x => layerSize (rest202 A t h x-leg194 (propMatrix192 A t)ᵀ h x)
      e (V (faceHessian A (η/n)))<r ∧
      e (V (productInput A (wrappedWindow g n) B η u))<r := by
  obtain ⟨C,_,_,_,q⟩ := r23_201 p a scale hd aspect g hg hb u j
  have v := (error_limit202 η R).mul_const C
  rw [zero_mul] at v
  filter_upwards [q,v.eventually_lt_const hr] with n z e
  obtain ⟨s,b⟩ := z
  exact ⟨s,fun _ ht h => ⟨(short202 p (a n) s ht h _ (b η).2.1).trans_lt e,
    (short202 p (a n) s ht h _ (b η).2.2).trans_lt e⟩⟩

include scale hd aspect hg in
theorem r23_202_total (ha : 0<α) (d : 0<δ) (hB : δ≤B)
    (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) (l : List (FixedProduct (ℓ*B))) (j : ℕ)
    (η R : ℝ) {r : ℝ} (hr : 0<r) :
    ∀ᶠ n in atTop,∃ s : 3*ε n<ν^4,∀ t ∈ Icc (0:ℝ) R,∀ h : Fin (layerPred j+3),
      let x := K₀ n s β l η j
      layerSize (rest202 (W n s) t h x-leg194 (propMatrix192 (W n s) t)ᵀ h x)<r := by
  obtain ⟨b,_,_,_,_,q⟩ := r23_201_total p a scale hd aspect g hg ha d hB β l j
  have v := (error_limit202 η R).mul_const (b η)
  rw [zero_mul] at v
  filter_upwards [q,v.eventually_lt_const hr] with n z e
  obtain ⟨s,w⟩ := z
  exact ⟨s,fun _ ht h => (short202 p (a n) s ht h _ (w η).2).trans_lt e⟩

end
end SlabHeat3D.EulerSum
