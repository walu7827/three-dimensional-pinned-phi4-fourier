import SlabHeat3D.Sep194Separated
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

local notation "Iₙ" => fun n => Site n (m n)
local notation "Jₙ" => fun n => SlabCoord (Iₙ n)
local notation "K₀" => fun n s β l η j => Subtype.val (slabV195 (W n s) B (η/n) (halfSlots (F n (W n s) β l η)) j)

include scale hd aspect hg in
/-- The true Gram correction acting on the selected drift
in R22 (194) contributes o(ε²). Keep the same Gram and diagonal
projection for the still outstanding second-order terms. -/
theorem gram_product194 (ha : 0<α) (d : 0<δ) (hB : δ≤B)
    (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) (l : List (FixedProduct (ℓ*B))) (j : ℕ) :
    ∃ b : ℝ → ℝ,Integrable b ∧ (∀ η,0≤b η) ∧
      ∀ t : ℝ,0<t → ∀ᶠ n in atTop,∃ s : 3*ε n<ν^4,
      let V := W n s
      let T := symmetricTensors (Jₙ n) (layerPred j+3)
      ∃ (O : T →ₗ[ℂ] (Phase n (m n) → ℂ)) (E : T ≃ₗ[ℂ] T) (Q : T →ₗ[ℂ] T),
        DiagonalGradeEstimate V ν 1 (ε n) (radius195 ν 1 (layerPred j)) O E Q ∧
        ∀ η : ℝ,∃ Z : T,
          Z.val=selectedDrift V V⁻¹ (K₀ n s β l η j) ∧
          layerSize Z.val≤t*b η ∧
          layerSize ((3*(ε n:ℂ)) • ((E Z).val-Z.val))≤ε n^2*(t*b η) := by
  obtain ⟨q,iq,qp,off⟩ := offsets194 p a scale hd aspect g hg ha d hB β l j _ (drift194 p a)
  let r := radius195 ν 1 (layerPred j)
  let C := ((layerPred j+3:ℕ):ℝ)^2*(1+1/ν)^2*2
  have rp : 0≤r := (Real.exp_pos _).le
  have cp : 0≤C := by unfold C; positivity
  refine ⟨fun η => (1+3*r)*C*q η,iq.const_mul _,fun η => mul_nonneg (by positivity) (qp η),?_⟩
  intro t ht
  have small : ∀ᶠ n in atTop,ε n*r≤1/10 := by
    apply ((coupling198 a scale).mul_const _).eventually_le_const
    rw [zero_mul]; norm_num
  filter_upwards [small,off t ht] with n sm h
  obtain ⟨s,read⟩ := h
  obtain ⟨O,E,Q,est⟩ := diagonal_drift_second_line (n:=n) (M:=m n) (k:=layerPred j+2)
    p zero_le_one (a n) s (le_refl (layerPred j+3)) le_rfl sm
  refine ⟨s,O,E,Q,est,?_⟩
  intro η
  let V := W n s
  let K := slabV195 V B (η/n) (halfSlots (F n V β l η)) j
  let Z : symmetricTensors (Jₙ n) (layerPred j+3) :=
    ⟨selectedDrift V V⁻¹ K.val,selected_drift_symmetric V V⁻¹ K.property⟩
  refine ⟨Z,rfl,?_⟩
  have y := qp η
  have z : layerSize Z.val≤C*(t*q η) := by
    refine (selected194 (k:=layerPred j+2) p (a n) s _ (mul_nonneg ht.le y)
      (fun i e => (read η i e (0,0,0) ![false,false]).2)).trans_eq ?_
    unfold C
    ring
  have b : 0≤C*(t*q η) := by positivity
  have ep := a n
  constructor
  · exact z.trans (by nlinarith only [mul_nonneg rp b])
  rw [smul_layer_size,norm_mul,Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ep]
  have w := div_le_div_of_nonneg_right (est.near Z) (Real.sqrt_nonneg (slabVolume n (m n)))
  rw [mul_div_assoc] at w
  refine (mul_le_mul_of_nonneg_left (w.trans (mul_le_mul_of_nonneg_left z
    (show 0≤ε n*r by positivity))) (show 0≤3*ε n by positivity)).trans ?_
  change 3*ε n*(ε n*r*(C*(t*q η)))≤_
  nlinarith only [mul_nonneg (sq_nonneg (ε n)) b]

end
end SlabHeat3D.EulerSum
