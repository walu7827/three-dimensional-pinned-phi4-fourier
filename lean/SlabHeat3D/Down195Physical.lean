import SlabHeat3D.Down195Board
import SlabHeat3D.Down195Frequency
import SlabHeat3D.Cross198Board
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
/-- R22 (195) on the full input of (199). For every fixed layer l=j+1
the actual descent differs from the positive triple return by o(ε²)
in the volume norm. The vanishing factor multiplies a single integrable
frequency envelope. This formulation also works at zero coupling. -/
theorem r22_195 (ha : 0<α) (d : 0<δ) (hB : δ≤B)
    (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) (l : List (FixedProduct (ℓ*B))) (j : ℕ) :
    Tendsto (fun n : ℕ => (Real.sqrt n)⁻¹+ε n) atTop (𝓝 0) ∧
    ∃ b : ℝ → ℝ,Integrable b ∧ (∀ η,0≤b η) ∧
      ∀ᶠ n in atTop,∃ s : 3*ε n<ν^4,∀ η : ℝ,
        let V := W n s
        let K := slabV195 V B (η/n) (halfSlots (F n V β l η)) j
        ∃ Y : symmetricTensors (SlabCoord (Site n (m n))) (layerPred j+1),
          IsDescent195 p zero_le_one (a n) s K Y ∧
          layerSize (Y.val-(ε n:ℂ) •
            (mult197 (layerPred j) • return197 V true (Equiv.refl _) K.val))≤
            ε n^2*(((Real.sqrt n)⁻¹+ε n)*b η) := by
  have e := coupling198 a scale
  constructor
  · have z : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    simpa only [add_zero] using z.inv_tendsto_atTop.add e
  obtain ⟨q,iq,qp,h⟩ := frequency195 p a scale hd aspect g hg ha d hB β l j
  let k := layerPred j
  let c := pairCost195 ν 1 k
  let f := sizeCost195 ν 1 k
  have dp := return_cost_nonneg k p
  have cp : 0≤c := by unfold c pairCost195 radius195; positivity
  have fp : 0≤f := by unfold f sizeCost195 radius195; positivity
  refine ⟨fun η => (c+f)*q η,iq.const_mul _,fun η => mul_nonneg (add_nonneg cp fp) (qp η),?_⟩
  have small : ∀ᶠ n in atTop,ε n*radius195 ν 1 k≤1/10 := by
    apply (e.mul_const _).eventually_le_const
    rw [zero_mul]; norm_num
  filter_upwards [small,h,eventually_gt_atTop 0] with n t v hn
  obtain ⟨s,hw⟩ := v
  refine ⟨s,fun η => ?_⟩
  let V := W n s
  let K := slabV195 V B (η/n) (halfSlots (F n V β l η)) j
  obtain ⟨Y,actual,err⟩ := board195 p zero_le_one (a n) s hn t K
  refine ⟨Y,actual,err.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))⟩
  have u := hw η
  refine (add_le_add (mul_le_mul_of_nonneg_left u.2 cp)
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left u.1 fp) (a n))).trans ?_
  have qp' := qp η
  have ep := a n
  nlinarith only [show 0≤(Real.sqrt n)⁻¹*f*q η by positivity,
    show 0≤ε n*c*q η by positivity]

end
end SlabHeat3D.EulerSum
