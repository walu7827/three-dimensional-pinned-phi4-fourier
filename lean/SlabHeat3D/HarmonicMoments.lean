import SlabHeat3D.HarmonicScore
import SlabHeat3D.PairedAppell
namespace SlabHeat3D
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false

open scoped Matrix
variable {n M : ℕ} [NeZero M] {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
    (hs : 3*ε<ν^4) {h : ℝ} (hh : h ∈ Set.Icc (0:ℝ) 1)
local notation "J" => SlabCoord (Site n M)
local notation "v" => hartreeProfile n M hν hg he hs
local notation "μ" => staticLaw ν g ε v h
local notation "I" => Site n M
local notation "U" => hartreeEnergyRoot n M hν hg he hs
local notation "H" => physicalHartree n M hν hg he hs
variable {k l L : ℕ}
local notation "ρ" => referenceGibbs U
local notation "γ" => gibbs n M ν g ε
local notation "T" => DegreeIndex J L
local notation "R" => Real.exp (chartExponent ν g (variationExponent ν g)*((L:ℝ)+1)^2)
local notation "Ph" => Phase n M
local notation "TG" => Function.HasTemperateGrowth
variable {α : Type*} [DecidableEq α]
local notation "Y" => fun (j : J) (x : Ph) => energyChart U x j

theorem harmonic_probability : IsProbabilityMeasure ρ := by
  rw [←static_law_harmonic hν hg he hs]
  exact static_probability hν hg he v
    (fun i => ((physical_hartree_self_consistent hν hg he hs).1 i).1.le)
    (show (0:ℝ) ∈ Set.Icc (0:ℝ) 1 by simp)

theorem harmonic_label_integrable (a : α → J) (s : Finset α) :
    Integrable (fun x => labelProduct (Y ∘ a) x s) ρ :=
  harmonic_integrable hν hg he hs
    (label_product_growth (F:=Y ∘ a) (fun i => (energy_chart_linear_poly U (a i)).temperate) s)

theorem harmonic_product_direction (a : α → J) (s : Finset α) (i : J) (x : Ph) :
    fderiv ℝ (fun y => labelProduct (Y ∘ a) y s) x (decodeEnergy U⁻¹ (Pi.single i 1))=
      ∑ j ∈ s,(if a j=i then (1:ℝ) else 0)*labelProduct (Y ∘ a) x (s.erase j) := by
  let d := decodeEnergy U⁻¹ (Pi.single i 1)
  let f := fun j => energyLeg U (a j)
  have e (j : α) : f j d=if a j=i then 1 else 0 := by
    change energyChart U (decodeEnergy U⁻¹ (Pi.single i 1)) (a j)=_
    rw [chart_decode_energy _ _ (physical_energy_root_inverse hν hg he hs).2.1,Pi.single_apply]
  change fderiv ℝ (fun y => ∏ j ∈ s,f j y) x d=_
  rw [fderiv_finset_prod (g:=fun j => ⇑(f j)) (fun j _ => (f j).differentiableAt),
    ContinuousLinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [(f j).fderiv,ContinuousLinearMap.smul_apply,smul_eq_mul,e,mul_comm]
  rfl

variable [Fintype α]

/-- Gaussian pairing in the actual Hartree reference law. Repeated
coordinates have separate occurrence labels. -/
theorem harmonic_moment_pair (a : α → J) (i : α) :
    markMoment i (labelMoment ρ (Y ∘ a))=
      pairContract i (fun j => if a j=a i then 1 else 0) (labelMoment ρ (Y ∘ a)) := by
  funext s
  rw [pair_contract_value,markMoment]
  by_cases hi : i ∈ s
  · rw [if_pos hi,one_mul,if_pos hi,labelMoment]
    simp_rw [fun x => (Finset.prod_erase_mul s (fun j => (Y ∘ a) j x) hi).symm]
    have tg := label_product_growth (F:=Y ∘ a)
      (fun j => (energy_chart_linear_poly U (a j)).temperate) (s.erase i)
    have b := harmonic_parts hν hg he hs (a i) (f:=fun x => labelProduct (Y ∘ a) x (s.erase i)) tg
    change (∫ x,labelProduct (Y ∘ a) x (s.erase i)*energyChart U x (a i) ∂ρ)=_
    rw [b]
    simp_rw [harmonic_product_direction]
    rw [integral_finset_sum _ (fun j _ => (harmonic_label_integrable hν hg he hs a
      ((s.erase i).erase j)).const_mul _)]
    simp only [integral_const_mul,labelMoment,labelProduct]
  simp [hi]

end
end SlabHeat3D
