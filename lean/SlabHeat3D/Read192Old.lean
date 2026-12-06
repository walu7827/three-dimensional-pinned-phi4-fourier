import SlabHeat3D.Read193Physical
import SlabHeat3D.Read193Offset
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

variable (hl : 0<ℓ) {α δ : ℝ}
local notation "F" => fun n V (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) l η => totalInput V (wrappedWindow g n) (α*ε n^2) δ B η β l

include scale hd aspect hg in
/-- R22 (192) when both marked legs are old. Keep the normalization
outside the full offset reading. The fixed-time mixed case is separate. -/
theorem r22_192_old (ha : 0<α) (d : 0<δ) (hB : δ≤B)
    (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) (l : List (FixedProduct (ℓ*B))) (j : ℕ)
    (η : ℝ) (t : Path191 (j+1)) (e : MarkLayout (layerPred j+3) (layerPred j+1))
    (old : ¬touchesNew e) (c : Fin 2 → Bool) (u : RelativeStep) :
    Tendsto (fun n => if s : 3*ε n<ν^4 then
      let x := halfSlots (F n (W n s) β l η)
      let y := v191 (W n s) B (η/n) x (j+1) t
      Real.sqrt n*(cLength (offset193 u (W n s) 0 e c y)/Real.sqrt (slabVolume n (m n)))
      else 0) atTop (𝓝 0) := by
  obtain ⟨b,_,_,h⟩ := r22_193 p a scale hd aspect g hg ha d hB β l j
  have z := oldFactor193_zero.const_mul (b η)
  rw [mul_zero] at z
  refine squeeze_zero' ?_ ?_ z
  · filter_upwards [h] with n q
    obtain ⟨s,_⟩ := q
    rw [dif_pos s]
    exact mul_nonneg (Real.sqrt_nonneg _) (div_nonneg (coeff_nonneg _) (Real.sqrt_nonneg _))
  filter_upwards [h] with n q
  obtain ⟨s,v⟩ := q
  rw [dif_pos s]
  exact (v η t e c u).2.1 old

include scale hd aspect hg in
/-- One or two new marks. The late part can be deleted before fixing
the remaining propagation time in the mixed case. The size threshold
is independent of the cutoff, and of all the labels. -/
theorem r22_192_late (ha : 0<α) (d : 0<δ) (hB : δ≤B)
    (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) (l : List (FixedProduct (ℓ*B))) (j : ℕ)
    (η : ℝ) {r : ℝ} (hr : 0<r) :
    ∃ N : ℕ,∀ᶠ T in atTop,∀ n≥N,∃ s : 3*ε n<ν^4,
      ∀ t : Path191 (j+1),∀ e : MarkLayout (layerPred j+3) (layerPred j+1),
      touchesNew e → ∀ c : Fin 2 → Bool,∀ u : RelativeStep,
        let x := halfSlots (F n (W n s) β l η)
        let y := late193 (W n s) B (η/n) x j t T
        Real.sqrt n*(cLength (offset193 u (W n s) 0 e c y)/Real.sqrt (slabVolume n (m n)))<r := by
  obtain ⟨b,_,_,h⟩ := r22_193 p a scale hd aspect g hg ha d hB β l j
  obtain ⟨N,k⟩ := eventually_atTop.1 h
  have z := delay193_atTop.const_mul (b η)
  rw [mul_zero] at z
  refine ⟨N,?_⟩
  filter_upwards [eventually_ge_atTop 0,z.eventually_lt_const hr] with T ht w
  intro n hn
  obtain ⟨s,v⟩ := k n hn
  exact ⟨s,fun t e hit c u => ((v η t e c u).2.2 hit T ht).trans_lt w⟩

end
end SlabHeat3D.EulerSum
