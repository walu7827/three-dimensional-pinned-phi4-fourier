import SlabHeat3D.Low152Weights
import SlabHeat3D.Parts152Physical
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

include scale hd aspect hg hl
theorem low152_fixed (ha : 0<α) (d : 0<δ) (hB : δ≤B)
    (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) (l : List (FixedProduct (ℓ*B))) (η : ℝ) :
    Tendsto (fun n => boardLow152 (m:=m) p a g α δ B β l n η) atTop (𝓝 0) := by
  have hb := d.le.trans hB
  have v := r17_152_generator p a scale hd aspect hl g hg ha d hB β l η (fun _ => 0)
    (fun _ => le_rfl) (Eventually.of_forall fun n => by positivity)
  have t := (scale.mul v).const_mul (lowCost152 ν B*(1+1/ν)^4)
  rw [mul_zero,mul_zero] at t
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ t
  filter_upwards [fourth_boards p a scale,positive152 a scale hl] with n h hp
  obtain ⟨s,hn⟩ := h
  have np : (0:ℝ)<n := by exact_mod_cast hn
  simp only [boardLow152,dif_pos s]
  refine (lowValue152_small p (a n) s hn hb (η/n) (F n (W n s) β l η)).trans_eq ?_
  congr 1
  unfold rawQ152
  field_simp

theorem low152_limit (ha : 0<α) (d : 0<δ) (hB : δ≤B)
    (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) (l : List (FixedProduct (ℓ*B)))
    (i : ∀ᶠ n in atTop,Integrable (boardLow152 (m:=m) p a g α δ B β l n)) :
    Fades128 (boardLow152 (m:=m) p a g α δ B β l) := by
  obtain ⟨w,iw,r⟩ := lowEnvelope152 p a scale hd aspect g hg hl ha d hB β l
  have t := tendsto_integral_filter_of_dominated_convergence
    («F»:=boardLow152 (m:=m) p a g α δ B β l) (f:=fun _ => (0:ℂ)) w
    (i.mono fun _ h => h.aestronglyMeasurable) (r.mono fun _ h => ae_of_all _ h) iw
    (ae_of_all _ (low152_fixed p a scale hd aspect g hg hl ha d hB β l))
  rw [integral_zero] at t
  exact ⟨i,t⟩

end
end SlabHeat3D.EulerSum
