import SlabHeat3D.Return197Labels
import SlabHeat3D.Return197Bound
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
/-- R22 (197), before summing the labelled terms. One old leg suffices
even when it is the third leg. The returned momentum occupies slot zero. -/
theorem r22_197_old (ha : 0<α) (d : 0<δ) (hB : δ≤B)
    (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) (l : List (FixedProduct (ℓ*B))) (j : ℕ)
    (η : ℝ) (t : Path191 (j+1)) (hj : 0<j)
    (σ : Equiv.Perm (Fin (layerPred j+3))) (old : hasOld197 σ) :
    Tendsto (fun n => if s : 3*ε n<ν^4 then
      let x := halfSlots (F n (W n s) β l η)
      let y := v191 (W n s) B (η/n) x (j+1) t
      Real.sqrt n*layerSize (send197 (W n s) true (triple197 (W n s) σ y))
      else 0) atTop (𝓝 0) := by
  obtain ⟨τ,hτ,eq⟩ := choose_pair197 σ old
  have h := (r22_192 p a scale hd aspect g hg ha d hB β l j η t (pair197 τ) hj hτ
    (fun _ => false) (0,0,0)).const_mul (readingScale ν^2)
  rw [mul_zero] at h
  refine squeeze_zero' ?_ ?_ h
  · filter_upwards with n
    split
    · exact mul_nonneg (Real.sqrt_nonneg _) (layer_size_nonneg _)
    · exact le_rfl
  filter_upwards with n
  by_cases s : 3*ε n<ν^4
  · simp only [dif_pos s,zero_offset197]
    rw [mul_left_comm (readingScale ν^2)]
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    rw [eq]
    exact third_bound197 p (a n) s true τ _
  · simp only [dif_neg s,mul_zero,le_refl]

end
end SlabHeat3D.EulerSum
