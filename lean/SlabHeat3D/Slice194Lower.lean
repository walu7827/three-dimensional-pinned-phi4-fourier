import SlabHeat3D.Slice194Projection
import SlabHeat3D.Slice194Physical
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
/-- Before multiplying by the layer degree in the principal gradient,
the full vector of projected slices is little-o of ε in Gibbs norm. -/
theorem physical_slice_projection194 (ha : 0<α) (d : 0<δ) (hB : δ≤B)
    (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) (l : List (FixedProduct (ℓ*B))) (j : ℕ) :
    ∃ b : ℝ → ℝ,Integrable b ∧ (∀ η,0≤b η) ∧
      ∀ t : ℝ,0<t → ∀ᶠ n in atTop,∃ s : 3*ε n<ν^4,∀ η : ℝ,
        let V := W n s
        let μ := gibbs n (m n) ν 1 (ε n)
        let K := K₀ n s β l η j
        let f := fun i => energyAppellTensor V μ (headSlices K i)-
          physicalGrade p zero_le_one (a n) V (headSlices K i)
        (∀ i,Integrable (fun x => ‖f i x‖^2) μ) ∧
        (∑ i,∫ x,‖f i x‖^2 ∂μ)/slabVolume n (m n)≤8*(ε n*(t*b η))^2 := by
  let L := layerPred j+1
  choose b ib bp hw using fun k : Fin (L+1) =>
    slice_multi194 p a scale hd aspect g hg ha d hB β l j k.val false
  refine ⟨fun η => ∑ k,b k η,integrable_finset_sum univ (fun k _ => ib k),
    fun η => sum_nonneg (fun k _ => bp k η),?_⟩
  intro t ht
  have small : ∀ᶠ n in atTop,ε n*Real.exp (max 0 (degreeExponent ν 1)*((L:ℝ)+1)^4)≤1/10 := by
    apply ((coupling198 a scale).mul_const _).eventually_le_const
    rw [zero_mul]; norm_num
  filter_upwards [small,eventually_all.mpr (fun k => hw k t ht)] with n sm h
  obtain ⟨s,_⟩ := h 0
  refine ⟨s,fun η => ?_⟩
  apply slice_project194 p (a n) s sm
  rw [mul_sum,mul_sum]
  apply sum_le_sum
  intro k _
  obtain ⟨_,u⟩ := h k
  simpa only [lower_action194 _ _ _ k.isLt,power194,Bool.false_eq_true,if_false] using u η

end
end SlabHeat3D.EulerSum
