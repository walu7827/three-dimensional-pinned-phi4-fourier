import SlabHeat3D.Return197Factor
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
/-- R22 (197) after the exact permutation count. The labelled v terms
still include the signed rise and all propagation on the untouched legs. -/
theorem r22_197_six (ha : 0<α) (d : 0<δ) (hB : δ≤B)
    (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) (l : List (FixedProduct (ℓ*B))) (j : ℕ)
    (η : ℝ) (hj : 0<j) :
    Tendsto (fun n => if s : 3*ε n<ν^4 then
      let V := W n s
      let x := halfSlots (F n V β l η)
      let Y := layerY V (R₀ n) (w n η) x (j+1)
      let T := ∑ t,return197 V true (Equiv.refl _) (v191 V B (η/n) x (j+1) t)
      let c := ((layerPred j+3:ℕ):ℂ)*((layerPred j+2:ℕ):ℂ)*((layerPred j+1:ℕ):ℂ)
      layerSize (z n ^ j • (c • return197 V true (Equiv.refl _) Y)-
        (Real.sqrt n:ℂ) • ((6:ℂ) • T))
      else 0) atTop (𝓝 0) := by
  apply (r22_197_keep p a scale hd aspect g hg ha d hB β l j η hj).congr
  intro n
  by_cases s : 3*ε n<ν^4
  · simp only [dif_pos s]
    rw [←kept_six197,smul_comm (Real.sqrt n:ℂ)]
    rfl
  · simp only [dif_neg s]

include scale hd aspect hg in
/-- The first-order coefficient in (198) after the same count at degree six.
The inner sum still contains the negative sign of the rise. -/
theorem r22_198_six (ha : 0<α) (d : 0<δ) (hB : δ≤B)
    (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) (l : List (FixedProduct (ℓ*B)))
    (η : ℝ) :
    Tendsto (fun n => if s : 3*ε n<ν^4 then
      let V := W n s
      let x := halfSlots (F n V β l η)
      let X := nextLayerX V (R₀ n) (w n η) x 1
      let T := ∑ t,return197 V false (Equiv.refl _) (u191 V B (η/n) x 1 t)
      layerSize ((-120*(ε n:ℂ)) • return197 V false (Equiv.refl _) X-
        (-6*(ε n:ℂ)*(Real.sqrt n:ℂ)) • T)
      else 0) atTop (𝓝 0) := by
  apply (r22_198_keep p a scale hd aspect g hg ha d hB β l η).congr
  intro n
  by_cases s : 3*ε n<ν^4
  · simp only [dif_pos s]
    have c : mult197 (layerPred 1)=120 := by norm_num [mult197,layerPred]
    rw [show -120*(ε n:ℂ)*(Real.sqrt n:ℂ)=
          (-(ε n:ℂ)*(Real.sqrt n:ℂ))*mult197 (layerPred 1) by rw [c]; ring,
        ←smul_smul (-(ε n:ℂ)*(Real.sqrt n:ℂ)) (mult197 (layerPred 1)),
        kept_six197,smul_smul (-(ε n:ℂ)*(Real.sqrt n:ℂ))]
    rw [show (-(ε n:ℂ)*(Real.sqrt n:ℂ))*6= -6*(ε n:ℂ)*(Real.sqrt n:ℂ) by ring]
  · simp only [dif_neg s]

end
end SlabHeat3D.EulerSum
