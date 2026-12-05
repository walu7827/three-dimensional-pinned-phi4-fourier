import SlabHeat3D.LinearGibbsGrade
namespace SlabHeat3D
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false

open scoped Matrix ComplexConjugate
variable {n M : ℕ} [NeZero M] {k l L : ℕ}
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Ph" => Phase n M
local notation "T" => DegreeIndex J L
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
    (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg he hs
local notation "γ" => gibbs n M ν g ε
local notation "D" => Real.exp (chartExponent ν g (variationExponent ν g)*((L:ℝ)+1)^2)
local notation "TG" => Function.HasTemperateGrowth
local notation "B" => energyDriftMatrix U
local notation "V" => slabVolume n M
local notation "X" => Fin (k+1) → J
local notation "F" => driftCost ν g
local notation "S" => symmetricTensors J (k+1)

/-- The actual generator pairing is linear in the right coefficient
and in the conjugated left coefficient. The right linearity uses
the full interacting Green identity. -/
theorem generator_dual (O : S →ₗ[ℂ] (Ph → ℂ)) (ho : ∀ K,IsGibbsGrade U γ K.val (O K)) :
    ∃ T' : S →ₗ[ℂ] Module.Dual ℂ S,∀ K H,
      T' K H=(∫ x,conj (O (tensorConj H) x)*equilibriumAction ν g ε (O K) x ∂γ)/
        ((k+1).factorial:ℂ) := by
  let z := fun K H => ∫ x,conj (O (tensorConj H) x)*equilibriumAction ν g ε (O K) x ∂γ
  have green (K H) := orthogonal_generator_pair hν hg he hs (ho (tensorConj H)) (ho K)
  have eq (K H) : z K H=(∫ x,energyGradientPair U U⁻¹ (O (tensorConj H)) (O K) x ∂γ) :=
    (green K H).2.2
  have add (K P H) : z (K+P) H=z K H+z P H := by
    rw [eq,eq,eq,←integral_add (green K H).2.1 (green P H).2.1,map_add]
    apply integral_congr_ae; filter_upwards with x
    simp only [energyGradientPair,energyPartial,
      fderiv_add ((grade_growth (ho K)).1.differentiable (by simp) x)
        ((grade_growth (ho P)).1.differentiable (by simp) x),
      ContinuousLinearMap.add_apply,mul_add,sum_add_distrib]
  have scale (c : ℂ) (K H) : z (c • K) H=c*z K H := by
    rw [eq,eq,←integral_const_mul,map_smul]
    apply integral_congr_ae; filter_upwards with x
    simp only [energyGradientPair,energyPartial,
      fderiv_const_smul ((grade_growth (ho K)).1.differentiable (by simp) x),
      ContinuousLinearMap.smul_apply,smul_eq_mul,mul_sum]
    apply sum_congr rfl; intro r _
    apply sum_congr rfl; intro i _
    ring
  have add' (K H P) : z K (H+P)=z K H+z K P := by
    have e : tensorConj (H+P)=tensorConj H+tensorConj P :=
      Subtype.ext (funext (fun t => map_add (starRingEnd ℂ) (H.val t) (P.val t)))
    unfold z
    rw [e,map_add]
    simp only [Pi.add_apply,map_add,add_mul]
    exact integral_add (green K H).1 (green K P).1
  have scale' (c : ℂ) (K H) : z K (c • H)=c*z K H := by
    have e : tensorConj (c • H)=conj c • tensorConj H :=
      Subtype.ext (funext (fun t => map_mul (starRingEnd ℂ) c (H.val t)))
    unfold z
    rw [e,map_smul,←integral_const_mul]
    simp only [Pi.smul_apply,smul_eq_mul,map_mul,starRingEnd_self_apply,mul_assoc]
  let A := LinearMap.mk₂ ℂ z add scale add' scale'
  refine ⟨(((k+1).factorial:ℂ)⁻¹) • A,fun K H => ?_⟩
  change ((k+1).factorial:ℂ)⁻¹*z K H=z K H/_
  rw [div_eq_inv_mul]

end
end SlabHeat3D
