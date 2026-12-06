import SlabHeat3D.Proj194Board
import SlabHeat3D.Proj194Sum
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
/-- R22 (194), second bullet. The same estimate applies to the layer
and its harmonic image. The Gram bound holds for the very operator
chosen in (175), with no need to choose it anew at each frequency. -/
theorem physical_projection194 (ha : 0<α) (d : 0<δ) (hB : δ≤B)
    (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) (l : List (FixedProduct (ℓ*B))) (j : ℕ) :
    ∃ b : ℝ → ℝ,Integrable b ∧ (∀ η,0≤b η) ∧
      ∀ t : ℝ,0<t → ∀ᶠ n in atTop,∃ s : 3*ε n<ν^4,∀ η : ℝ,
        let V := W n s
        let μ := gibbs n (m n) ν 1 (ε n)
        let K := K₀ n s β l η j
        let T := symmetricTensors (Jₙ n) (layerPred j+3)
        ∀ Y : T,Y.val=K ∨ Y.val=harmonicAction V K →
          projection194 p (a n) s Y.val (ε n*(t*b η)) ∧
          ∀ r o E q,DiagonalGradeEstimate V ν 1 (ε n) r o E q →
            layerSize ((E Y).val-act194 (normalizedGram V μ) Y.val)≤ε n^2*(t*b η) := by
  obtain ⟨b,ib,bp,w⟩ := sum_lower194 p a scale hd aspect g hg ha d hB β l j
  let L := layerPred j+2
  let R := Real.exp (chartExponent ν 1 (variationExponent ν 1)*(((L+1:ℕ):ℝ)+1)^2)
  have rp : 0<R := Real.exp_pos _
  refine ⟨fun η => (1+2*R)*b η,ib.const_mul _,fun η =>
    mul_nonneg (by positivity) (bp η),?_⟩
  intro t ht
  have small : ∀ᶠ n in atTop,ε n*Real.exp (max 0 (degreeExponent ν 1)*((L:ℝ)+1)^4)≤1/10 := by
    apply ((coupling198 a scale).mul_const _).eventually_le_const
    rw [zero_mul]; norm_num
  filter_upwards [small,w t ht] with n sm h
  obtain ⟨s,u⟩ := h
  obtain ⟨T,right,_,bound⟩ := principal_gram_inverse (n:=n) (M:=m n)
    p zero_le_one (a n) s (le_refl L) le_rfl sm
  refine ⟨s,fun η => ?_⟩
  dsimp only
  intro Y hy
  have v := u η Y.val hy
  have ep := a n
  have bp' := bp η
  have inc : ε n*(t*b η)≤ε n*(t*((1+2*R)*b η)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left bp' (by linarith : 1≤1+2*R)) ht.le) ep
  refine ⟨project194 p ep s sm T right bound Y.val
    (columns194 p ep s Y.val (v.trans inc)).2,?_⟩
  intro r o E q diag
  rw [diagonal_identify194 p ep s T right diag]
  refine (correction194 p ep s T bound Y.val (by positivity : 0≤ε n*(t*b η))
    (columns194 p ep s Y.val v).1).trans ?_
  change 2*R*ε n*(ε n*(t*b η))≤ε n^2*(t*((1+2*R)*b η))
  linarith only [show 0≤ε n^2*(t*b η) by positivity]

end
end SlabHeat3D.EulerSum
