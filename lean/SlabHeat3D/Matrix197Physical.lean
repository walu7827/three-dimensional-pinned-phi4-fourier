import SlabHeat3D.Matrix197Integral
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

local notation "R₀" => fun n => growingWindows B n
local notation "w" => fun n η => paperWeights (R₀ n) (fun _ => 1) (η/n)

include scale hd aspect hg in
/-- R22 (197) with l=j+1. Divide the full signed error by
(sqrt n)^j after taking the volume-normalized coefficient norm. -/
theorem r22_197 (ha : 0<α) (d : 0<δ) (hB : δ≤B)
    (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) (l : List (FixedProduct (ℓ*B))) (j : ℕ)
    (η : ℝ) (hj : 0<j) :
    Tendsto (fun n => if s : 3*ε n<ν^4 then
      let V := W n s
      let x := halfSlots (F n V β l η)
      let Y := layerY V (R₀ n) (w n η) x
      let D := mult197 (layerPred j) • return197 V true (Equiv.refl _) (Y (j+1))
      let T := ∫ t in Icc (0:ℝ) (R₀ n j),w n η j t • action197 V t true (Y j)
      layerSize (D+(6:ℂ) • T)/(Real.sqrt n)^j
      else 0) atTop (𝓝 0) := by
  apply (r22_197_six p a scale hd aspect g hg ha d hB β l j η hj).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  by_cases s : 3*ε n<ν^4
  · have sn : (Real.sqrt n:ℂ)≠0 := by exact_mod_cast (Real.sqrt_pos_of_pos (by positivity : 0<(n:ℝ))).ne'
    simp only [dif_pos s]
    rw [return_integral197 _ _ _ _ j hj,smul_comm (Real.sqrt n:ℂ) (6:ℂ),
      smul_inv_smul₀ sn,smul_neg,sub_neg_eq_add,smul_comm (6:ℂ),←smul_add,smul_layer_size,
      norm_pow,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
      inv_pow,inv_mul_eq_div]
    rfl
  · simp only [dif_neg s]

include scale hd aspect hg in
/-- The first-order coefficient in (198), before applying O₄ and
estimating the true Gram and lower projection errors. The sign of the
rise cancels the minus in -6 ε choose(6,3). -/
theorem r22_198_coefficient (ha : 0<α) (d : 0<δ) (hB : δ≤B)
    (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) (l : List (FixedProduct (ℓ*B)))
    (η : ℝ) :
    Tendsto (fun n => if s : 3*ε n<ν^4 then
      let V := W n s
      let x := halfSlots (F n V β l η)
      let X := nextLayerX V (R₀ n) (w n η) x 1
      let Y := layerY V (R₀ n) (w n η) x 1
      layerSize ((-120*(ε n:ℂ)) • return197 V false (Equiv.refl _) X-
        (6*(ε n:ℂ)) • action197 V 0 false Y)
      else 0) atTop (𝓝 0) := by
  apply (r22_198_six p a scale hd aspect g hg ha d hB β l η).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  by_cases s : 3*ε n<ν^4
  · have sn : (Real.sqrt n:ℂ)≠0 := by exact_mod_cast (Real.sqrt_pos_of_pos (by positivity : 0<(n:ℝ))).ne'
    simp only [dif_pos s]
    rw [return_birth198,smul_neg,smul_smul (-6*(ε n:ℂ)*(Real.sqrt n:ℂ)),
      mul_assoc (-6*(ε n:ℂ)),mul_inv_cancel₀ sn,mul_one,neg_mul (6:ℂ),neg_smul (6*(ε n:ℂ)),neg_neg]
  · simp only [dif_neg s]

end
end SlabHeat3D.EulerSum
