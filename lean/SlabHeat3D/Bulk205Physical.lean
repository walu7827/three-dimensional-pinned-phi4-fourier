import SlabHeat3D.Bulk205Symbol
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
/-- R23 (205) up to the infinite-lattice symbol comparison. The original
two inputs of (111) are still separate and have no clock weights. -/
theorem r23_205_periodic (hb : 0<B) (u : FixedProduct (ℓ*B)) (j : ℕ)
    (η : ℝ) {r : ℝ} (hr : 0<r) :
    ∀ᶠ T : ℝ in atTop,∀ᶠ n in atTop,∃ s : 3*ε n<ν^4,∀ h : Fin (layerPred j+3),
      let A := W n s
      let V := fun f => (slabV195 A B (η/n) (halfSlots f) j).val
      let e := fun x => layerSize (leg194 (localMatrix203 A B-periodicCut205 ν T) h x)
      e (V (faceHessian A (η/n)))<r ∧
      e (V (productInput A (wrappedWindow g n) B η u))<r := by
  obtain ⟨C,_,_,_,q⟩ := r23_201 p a scale hd aspect g hg hb u j
  filter_upwards [board_cut205 p a scale hd aspect hb η C hr] with T v
  filter_upwards [v,q] with n z y
  obtain ⟨s,b⟩ := y
  exact ⟨s,fun h => ⟨z s _ h _ (b η).2.1,z s _ h _ (b η).2.2⟩⟩

include scale hd aspect hg in
/-- Take the size limit at fixed cutoff, then remove the cutoff. This
uses decay only on the open board up to the original crossing time. -/
theorem r23_205_periodic_total (ha : 0<α) (d : 0<δ) (hB : δ≤B)
    (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) (l : List (FixedProduct (ℓ*B))) (j : ℕ)
    (η : ℝ) {r : ℝ} (hr : 0<r) :
    ∀ᶠ T : ℝ in atTop,∀ᶠ n in atTop,∃ s : 3*ε n<ν^4,∀ h : Fin (layerPred j+3),
      layerSize (leg194 (localMatrix203 (W n s) B-periodicCut205 ν T) h (K₀ n s β l η j))<r := by
  obtain ⟨b,_,_,_,_,q⟩ := r23_201_total p a scale hd aspect g hg ha d hB β l j
  filter_upwards [board_cut205 p a scale hd aspect (d.trans_le hB) η (b η) hr] with T v
  filter_upwards [v,q] with n z y
  obtain ⟨s,w⟩ := y
  exact ⟨s,fun h => z s _ h _ (w η).2⟩

end
end SlabHeat3D.EulerSum
