import SlabHeat3D.EnergyGreenMatrix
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

theorem phase_polys_growth {f : Ph → ℂ} (hf : f ∈ phasePolys n M L) : TG f := by
  unfold phasePolys at hf
  induction hf using Submodule.span_induction with
  | mem f h =>
    obtain ⟨_,_,p,hp,rfl⟩ := h
    exact Complex.ofRealCLM.hasTemperateGrowth.comp hp.temperate
  | zero => exact Function.HasTemperateGrowth.const 0
  | add _ _ _ _ a b => exact a.add b
  | smul c _ _ a => exact (Function.HasTemperateGrowth.const c).mul a

theorem grade_growth {B : Matrix I I ℝ} {m : Measure Ph} {K : (Fin (L+1) → J) → ℂ}
    {f : Ph → ℂ} (hf : IsGibbsGrade B m K f) : TG f := by
  have ht : TG (energyTop B K) := by
    apply Function.HasTemperateGrowth.sum
    intro a _
    exact (Complex.ofRealCLM.hasTemperateGrowth.comp
      (energy_subset_poly B a univ).temperate).mul (Function.HasTemperateGrowth.const _)
  simpa only [sub_add_cancel] using (phase_polys_growth hf.1).add ht

theorem energy_partial_component {f : Ph → ℂ} (hf : TG f) (A : Matrix I I ℝ)
    (i : J) (p : ℂ →L[ℝ] ℝ) (x : Ph) :
    p (energyPartial A i f x)=energyPartial A i (p ∘ f) x := by
  unfold energyPartial
  rw [(p.hasFDerivAt.comp x (hf.1.differentiable (by simp) x).hasFDerivAt).fderiv]
  rfl

end
end SlabHeat3D
