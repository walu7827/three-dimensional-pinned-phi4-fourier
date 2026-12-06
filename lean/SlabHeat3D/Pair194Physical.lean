import SlabHeat3D.Pair194Cancel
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
/-- R22 (194), all two-point blocks only. Both remainders have a common
integrable frequency bound at order ε⁴ for each fixed layer. -/
theorem physical_pair194 (ha : 0<α) (d : 0<δ) (hB : δ≤B)
    (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) (l : List (FixedProduct (ℓ*B))) (j : ℕ) :
    ∃ b : ℝ → ℝ,Integrable b ∧ (∀ η,0≤b η) ∧
      ∀ᶠ n in atTop,∃ s : 3*ε n<ν^4,∀ η : ℝ,
        let V := W n s
        let μ := gibbs n (m n) ν 1 (ε n)
        let K := K₀ n s β l η j
        let Z := star194 V ν (ε n)
        layerSize (pairAction194 V μ K-K-(ε n:ℂ)^2 • (∑ h,leg194 Z h K))≤ε n^4*b η ∧
        layerSize ((∑ h,slicedPair194 V μ h K)-pairAction194 V μ (harmonicAction V K)-
          (ε n:ℂ)^2 • massShift194 Z V K)≤ε n^4*b η := by
  obtain ⟨q,iq,qp,u⟩ := frequency195 p a scale hd aspect g hg ha d hB β l j
  let A := (3:ℝ)^(layerPred j+3)*forceGapCost ν^2
  let C := ((layerPred j+3:ℕ):ℝ)*3^(layerPred j+2)*forceGapCost ν^2*driftCost ν 1
  have fp := zero_le_one.trans (drift_cost_one (ν:=ν) (g:=1) zero_le_one)
  have ap : 0≤A := by unfold A; positivity
  have cp : 0≤C := by unfold C; positivity
  refine ⟨fun η => (A+C)*q η,iq.const_mul _,fun η => mul_nonneg (add_nonneg ap cp) (qp η),?_⟩
  have small : ∀ᶠ n in atTop,forceGapCost ν*ε n^2≤1 := by
    apply ((coupling198 a scale).pow 2 |>.const_mul (forceGapCost ν)).eventually_le_const
    norm_num
  filter_upwards [small,u] with n sm h
  obtain ⟨s,r⟩ := h
  refine ⟨s,fun η => ?_⟩
  let V := W n s
  let K := slabV195 V B (η/n) (halfSlots (F n V β l η)) j
  have size : layerSize K.val≤q η := (r η).1
  have bound (R : ℝ) (le : R≤A+C) :
      ε n^4*(R*layerSize K.val)≤ε n^4*((A+C)*q η) :=
    mul_le_mul_of_nonneg_left (mul_le_mul le size (layer_size_nonneg _) (add_nonneg ap cp))
      (by positivity)
  constructor
  · refine le_trans ?_ (bound A (le_add_of_nonneg_right cp))
    refine (div_le_div_of_nonneg_right (gram_edge194 p (a n) s sm K.property)
      (Real.sqrt_nonneg _)).trans_eq ?_
    unfold A layerSize
    ring
  refine le_trans ?_ (bound C (le_add_of_nonneg_left ap))
  refine (div_le_div_of_nonneg_right (shift_error194 (k:=layerPred j+2) p (a n) s sm K.property)
    (Real.sqrt_nonneg _)).trans_eq ?_
  unfold C layerSize
  ring
end
end SlabHeat3D.EulerSum
