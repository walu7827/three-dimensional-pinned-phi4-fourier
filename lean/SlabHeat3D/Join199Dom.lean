import SlabHeat3D.Join199Return
import SlabHeat3D.Join199Second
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

open Classical

include scale hd aspect hg in
/-- Keep the discarded permutations together as in (197). At delay
zero (193) bounds every pair uniformly, including the mixed pairs. -/
theorem triple_dom199 (ha : 0<α) (d : 0<δ) (hB : δ≤B)
    (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) (l : List (FixedProduct (ℓ*B))) (j : ℕ) (hj : 0<j) :
    ∃ b : ℝ → ℝ,Integrable b ∧ ∀ᶠ n in atTop,∀ s : 3*ε n<ν^4,∀ η,
      layerSize (tripleGap199 p (a n) s B η (x₀ n s β l η) j)/(Real.sqrt n)^j≤b η := by
  obtain ⟨b,ib,_,u⟩ := r22_193 p a scale hd aspect g hg ha d hB β l j
  let k := layerPred j
  let old := univ.filter (fun σ : Equiv.Perm (Fin (k+3)) => hasOld197 σ)
  let C := ‖mult197 k‖*(‖permWeight197 k‖*
    ((Fintype.card (Path191 (j+1)):ℝ)*((old.card:ℝ)*readingScale ν^2)))
  refine ⟨fun η => C*b η,ib.const_mul C,?_⟩
  filter_upwards [u,eventually_gt_atTop 0] with n h hn
  obtain ⟨s,f⟩ := h
  intro _ η
  let y := v191 (W n s) B (η/n) (x₀ n s β l η) (j+1)
  have one (t : Path191 (j+1)) (σ : Equiv.Perm (Fin (k+3))) :
      Real.sqrt n*layerSize (send197 (W n s) true (triple197 (W n s) σ (y t)))≤
        readingScale ν^2*b η := by
    have v := (f η t (pair197 σ) (fun _ => false) (0,0,0)).1 0 le_rfl
      (by rw [add_zero]; exact elapsed193_le (d.trans_le hB) n _)
    apply (mul_le_mul_of_nonneg_left (third_bound197 p (a n) s true σ (y t))
      (Real.sqrt_nonneg _)).trans
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    simpa [zero_offset197,delay193] using v
  rw [triple_eq199 p (a n) s B hn η _ j hj]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (discard_bound197 (W n s) true y) (Real.sqrt_nonneg _)) (norm_nonneg _)).trans
  unfold C
  rw [mul_left_comm (Real.sqrt n)]
  simp only [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  simp only [mul_sum]
  have v := sum_le_sum (s:=univ) (fun t _ => sum_le_sum (s:=old) (fun σ _ => one t σ))
  simpa only [sum_const,card_univ,nsmul_eq_mul] using v

end
end SlabHeat3D.EulerSum
