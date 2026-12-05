import SlabHeat3D.SymmetricTensorDual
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

private theorem add_grade {W : Matrix I I ℝ} {m : Measure Ph} {H K : X → ℂ}
    {a f : Ph → ℂ} (ha : IsGibbsGrade W m H a) (hf : IsGibbsGrade W m K f) :
    IsGibbsGrade W m (H+K) (a+f) := by
  constructor
  · have e : energyTop W (H+K)=energyTop W H+energyTop W K := by
      funext x; simp only [energyTop,Pi.add_apply,mul_add,sum_add_distrib]
    rw [e,add_sub_add_comm]
    exact Submodule.add_mem _ ha.1 hf.1
  intro p hp
  obtain ⟨ia,ea⟩ := ha.2 hp
  obtain ⟨ib,eb⟩ := hf.2 hp
  change Integrable _ m ∧ (∫ x,conj (p x)*(a+f) x ∂m)=0
  simp only [Pi.add_apply,mul_add]
  exact ⟨ia.add ib,by rw [integral_add ia ib,ea,eb,add_zero]⟩

private theorem scale_grade {W : Matrix I I ℝ} {m : Measure Ph} {K : X → ℂ}
    {f : Ph → ℂ} (hf : IsGibbsGrade W m K f) (c : ℂ) :
    IsGibbsGrade W m (c • K) (c • f) := by
  constructor
  · have e : energyTop W (c • K)=c • energyTop W K := by
      funext x
      simp only [energyTop,Pi.smul_apply,smul_eq_mul,mul_sum]
      exact sum_congr rfl (fun _ _ => mul_left_comm _ _ _)
    rw [e,←smul_sub]
    exact Submodule.smul_mem _ _ hf.1
  intro p hp
  obtain ⟨i,e⟩ := hf.2 hp
  change Integrable (fun x => conj (p x)*(c • f) x) m ∧ (∫ x,conj (p x)*(c • f) x ∂m)=0
  simp only [Pi.smul_apply,smul_eq_mul,mul_left_comm _ c]
  exact ⟨i.const_mul _,by rw [integral_const_mul,e,mul_zero]⟩

/-- Realize O_j linearly on the entire symmetric coefficient space,
with equality as functions on the actual phase space. -/
theorem linear_gibbs_grade {b : ℕ} {C : ℝ} (hb : k+1≤b) (hc : driftExponent ν g≤C)
    (small : ε*Real.exp (C*((b:ℝ)+1)^4)≤1/10) :
    ∃ O : S →ₗ[ℂ] (Ph → ℂ),∀ K,IsGibbsGrade U γ K.val (O K) := by
  choose f hf using fun K : S => (exists_unique_gibbs_grade hν hg he hs hb
    (grade_cost_le_twice ν g) (drift_small hg hc he small) K.val K.property).exists
  exact ⟨{toFun:=f
          map_add':=fun H K => gibbs_grade_unique hν hg he (hf (H+K))
            (add_grade (hf H) (hf K))
          map_smul':=fun c K => gibbs_grade_unique hν hg he (hf (c • K))
            (scale_grade (hf K) c)},hf⟩

end
end SlabHeat3D
