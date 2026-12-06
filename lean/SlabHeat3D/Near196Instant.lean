import SlabHeat3D.Near196Point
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

local notation "x₀" => fun n s β l η => halfSlots (F n (W n s) β l η)

include scale hd aspect hg in
theorem before_bound196 (ha : 0<α) (d : 0<δ) (hB : δ≤B)
    (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) (l : List (FixedProduct (ℓ*B))) (j : ℕ) (hj : 0<j)
    (η : ℝ) (q : Path191 (j+1)) :
    ∃ T : ℝ,0≤T ∧ ∀ᶠ n in atTop,∀ s,
      layerSize (before192 (W n s) B (η/n) (x₀ n s β l η) j q)≤T := by
  cases j with
  | zero => omega
  | succ i =>
    obtain ⟨b,_,h⟩ := r22_191_size p a scale hd aspect g hg ha d hB β l i
    refine ⟨‖b η‖,norm_nonneg _,?_⟩
    filter_upwards [h] with n u
    intro s
    let w : Path191 (i+1) × Fin (layerPred (i+1)+1) := q
    let Y := v191 (W n s) B (η/n) (x₀ n s β l η) (i+1) w.1
    have eq : layerSize (before192 (W n s) B (η/n) (x₀ n s β l η) (i+1) q)=layerSize Y :=
      congrArg (fun r => Real.sqrt r/Real.sqrt (slabVolume n (m n)))
        ((slotPerm (Equiv.swap 0 w.2)).sum_comp (fun v => ‖Y v‖^2))
    rw [eq]
    exact (le_add_of_nonneg_left (layer_size_nonneg _)).trans
      ((u s η w.1).trans (Real.le_norm_self _))

include scale hd aspect hg in
theorem instant196 (ha : 0<α) (d : 0<δ) (hB : δ≤B)
    (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) (l : List (FixedProduct (ℓ*B))) (j : ℕ) (hj : 0<j)
    (η : ℝ) (q : Path191 (j+1)) (σ : Equiv.Perm (Fin (layerPred j+3)))
    (e : LegPair (layerPred j+3)) (h : latest196 σ e) {t : ℝ} (ht : 0≤t) :
    Tendsto (fun n => if s : 3*ε n<ν^4 then
      term196 p (a n) s B η σ e (propagateSlots (W n s) t
        (u191 (W n s) B (η/n) (x₀ n s β l η) j q)) else 0) atTop (𝓝 0) := by
  obtain ⟨T,tp,u⟩ := before_bound196 p a scale hd aspect g hg ha d hB β l j hj η q
  exact point196 p a scale hd aspect (d.le.trans hB) η ht
    (fun n s => before192 (W n s) B (η/n) (x₀ n s β l η) j q) tp u σ e h

end
end SlabHeat3D.EulerSum
