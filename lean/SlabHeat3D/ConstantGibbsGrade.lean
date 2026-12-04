import SlabHeat3D.GibbsGradePower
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

/-- Degree zero in (173) has no lower space. The generating polynomial
is exactly its prescribed constant. -/
theorem constant_appell_grade (B : Matrix I I ℝ) (m : Measure Ph) [IsProbabilityMeasure m]
    (K : (Fin 0 → J) → ℂ) :
    energyAppellTensor B m K=energyTop B K ∧
    energyTop B K=(fun _ => K (Fin.elim0)) := by
  have e (a : Fin 0 → J) (x : Ph) : energyAppell B m a x=1 := by
    have t := congrFun (appell_normalization m (fun i y => energyChart B y (a i)) x) ∅
    rw [subset_product_empty] at t
    simpa [energyAppell,labelMoment,labelProduct] using t
  constructor
  · funext x
    simp [energyAppellTensor,energyTop,slotWeight,e]
  · funext x
    simp [energyTop,slotWeight,Subsingleton.elim (default : Fin 0 → J) Fin.elim0]

theorem constant_grade_pair (B : Matrix I I ℝ) (m : Measure Ph) [IsProbabilityMeasure m]
    (H K : (Fin 0 → J) → ℂ) :
    (∫ x,conj (energyTop B H x)*energyTop B K x ∂m)=∑ a,conj (H a)*K a := by
  rw [(constant_appell_grade B m H).2,(constant_appell_grade B m K).2]
  simp [Subsingleton.elim (default : Fin 0 → J) Fin.elim0]

end
end SlabHeat3D
