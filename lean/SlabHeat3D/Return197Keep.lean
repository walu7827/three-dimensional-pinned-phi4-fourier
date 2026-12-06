import SlabHeat3D.Return197Discard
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
local notation "z" => fun n : ℕ => ((Real.sqrt n : ℂ)⁻¹)

include scale hd aspect hg in
/-- R22 (195) into (197). After division by n^(j/2), only the
three newest labels remain. Their full contribution is retained. -/
theorem r22_197_keep (ha : 0<α) (d : 0<δ) (hB : δ≤B)
    (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) (l : List (FixedProduct (ℓ*B))) (j : ℕ)
    (η : ℝ) (hj : 0<j) :
    Tendsto (fun n => if s : 3*ε n<ν^4 then
      let V := W n s
      let x := halfSlots (F n V β l η)
      let Y := layerY V (R₀ n) (w n η) x (j+1)
      let T := kept197 V true (v191 V B (η/n) x (j+1))
      let c := ((layerPred j+3:ℕ):ℂ)*((layerPred j+2:ℕ):ℂ)*((layerPred j+1:ℕ):ℂ)
      layerSize (z n ^ j • (c • return197 V true (Equiv.refl _) Y)-
        c • ((Real.sqrt n:ℂ) • T))
      else 0) atTop (𝓝 0) := by
  let c := ((layerPred j+3:ℕ):ℂ)*((layerPred j+2:ℕ):ℂ)*((layerPred j+1:ℕ):ℂ)
  have h := (discard_limit197 (q:=fun n => 3*ε n<ν^4) (W) true
    (fun n s => v191 (W n s) B (η/n) (halfSlots (F n (W n s) β l η)) (j+1))
    (fun n => Real.sqrt n) (fun n => Real.sqrt_nonneg _)
    (fun t σ old => r22_197_old p a scale hd aspect g hg ha d hB β l j η t hj σ old)).const_mul ‖c‖
  rw [mul_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  by_cases s : 3*ε n<ν^4
  · simp only [dif_pos s,propagated191,map_smul]
    have sn : (Real.sqrt n:ℂ)≠0 := by exact_mod_cast (Real.sqrt_pos_of_pos (by positivity : 0<(n:ℝ))).ne'
    have norm : ‖(Real.sqrt n:ℂ)‖=Real.sqrt n := by
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
    have lift (K : ComplexSlots (SlabCoord (Site n (m n))) (layerPred j+1)) :
        Real.sqrt n*layerSize K=layerSize ((Real.sqrt n:ℂ) • K) := by rw [smul_layer_size,norm]
    rw [lift,←smul_layer_size,smul_sub (Real.sqrt n:ℂ),smul_sub,smul_smul (Real.sqrt n:ℂ),
      pow_succ',←mul_assoc,mul_inv_cancel₀ sn,one_mul,smul_comm c]
  · simp only [dif_neg s,mul_zero]

include scale hd aspect hg in
/-- R22 (198), the first-order six-to-four coefficient before applying
O₄. Its multiplier is -6 ε choose(6,3). The kept terms still contain
the minus sign of the incoming rise and return a position row. -/
theorem r22_198_keep (ha : 0<α) (d : 0<δ) (hB : δ≤B)
    (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) (l : List (FixedProduct (ℓ*B)))
    (η : ℝ) :
    Tendsto (fun n => if s : 3*ε n<ν^4 then
      let V := W n s
      let x := halfSlots (F n V β l η)
      let X := nextLayerX V (R₀ n) (w n η) x 1
      let T := kept197 V false (u191 V B (η/n) x 1)
      layerSize ((-120*(ε n:ℂ)) • return197 V false (Equiv.refl _) X-
        (-120*(ε n:ℂ)*(Real.sqrt n:ℂ)) • T)
      else 0) atTop (𝓝 0) := by
  have h := discard_limit197 (q:=fun n => 3*ε n<ν^4) (W) false
    (fun n s => u191 (W n s) B (η/n) (halfSlots (F n (W n s) β l η)) 1)
    (fun _ => 1) (fun _ => zero_le_one)
    (fun t σ old => by
      simpa only [one_mul] using r22_198_old p a scale hd aspect g hg ha d hB β l 1 η t (by decide) σ old)
  have d₀ : Tendsto (fun n => ε n*Real.sqrt n) atTop (𝓝 (Real.sqrt ℓ)) := by
    apply scale.sqrt.congr
    intro n
    rw [Real.sqrt_mul (by positivity : 0≤(n:ℝ)),Real.sqrt_sq (a n),mul_comm]
  have v := (((d₀.ofReal).const_mul (-120:ℂ)).norm).mul h
  rw [mul_zero] at v
  apply v.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  by_cases s : 3*ε n<ν^4
  · simp only [dif_pos s,one_mul,Complex.ofReal_mul,←mul_assoc]
    rw [←smul_layer_size,smul_sub,(normalized191 _ _ _ _ _).2,map_smul,pow_one,smul_smul,
      mul_assoc (-120*(ε n:ℂ)),mul_inv_cancel₀ (by exact_mod_cast
        (Real.sqrt_pos_of_pos (by positivity : 0<(n:ℝ))).ne'),mul_one]
  · simp only [dif_neg s,mul_zero]

end
end SlabHeat3D.EulerSum
