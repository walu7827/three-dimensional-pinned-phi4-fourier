import SlabHeat3D.DegreeBudget
import SlabHeat3D.EnergySlice
import SlabHeat3D.StaticParts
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


open Matrix

theorem harmonic_static_energy (x : Ph) :
    staticEnergy ν g ε v 0 x=(∑ j,energyChart U x j^2)/2 := by
  have e : (U *ᵥ x.1) ⬝ᵥ (U *ᵥ x.1)=x.1 ⬝ᵥ (H *ᵥ x.1) := by
    rw [dotProduct_mulVec,←mulVec_transpose,forward_root_symmetric,mulVec_mulVec,
      physical_energy_root_square,dotProduct_comm]
  rw [Fintype.sum_sum_type]
  simp only [energyChart,Sum.elim_inl,Sum.elim_inr,sq]
  change _=((U *ᵥ x.1) ⬝ᵥ (U *ᵥ x.1)+x.2 ⬝ᵥ x.2)/2
  rw [e]
  unfold staticEnergy energy
  rw [←energy_gap ν g ε v x]
  unfold physicalHartree
  ring

theorem harmonic_static_score (x : Ph) (i : J) :
    fderiv ℝ (staticEnergy ν g ε v 0) x (decodeEnergy U⁻¹ (Pi.single i 1))=
      energyChart U x i := by
  let d := decodeEnergy U⁻¹ (Pi.single i 1)
  have e (j : J) : energyLeg U j d=(Pi.single i 1 : J → ℝ) j :=
    congrFun (chart_decode_energy U U⁻¹ (physical_energy_root_inverse hν hg he hs).2.1 (Pi.single i 1)) j
  have f : staticEnergy ν g ε v 0=(fun y => (∑ j,energyLeg U j y^2)/2) :=
    funext (harmonic_static_energy hν hg he hs)
  have a := (HasFDerivAt.fun_sum (u:=Finset.univ)
    (fun j _ => ((energyLeg U j).hasFDerivAt (x:=x)).pow 2)).const_mul ((2:ℝ)⁻¹)
  simp only [←inv_mul_eq_div] at f
  rw [f,a.fderiv]
  change ((2:ℝ)⁻¹ • ∑ j,(2 • energyLeg U j x^(2-1)) • energyLeg U j : Ph →L[ℝ] ℝ) d=_
  simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.sum_apply,smul_eq_mul,e,
    Pi.single_apply,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',mem_univ,if_true]
  norm_num
  change (1/2:ℝ)*(2*energyChart U x i)=_
  ring

theorem harmonic_integrable {f : Ph → ℝ} (hf : TG f) : Integrable f ρ := by
  rw [←static_law_harmonic hν hg he hs]
  exact static_integrable hν hg he v
    (fun i => ((physical_hartree_self_consistent hν hg he hs).1 i).1.le) (show (0:ℝ) ∈ Set.Icc (0:ℝ) 1 by simp) hf

theorem harmonic_parts (i : J) {f : Ph → ℝ} (hf : TG f) :
    (∫ x,f x*energyChart U x i ∂ρ)=
      ∫ x,fderiv ℝ f x (decodeEnergy U⁻¹ (Pi.single i 1)) ∂ρ := by
  have e := static_parts hν hg he v
    (fun j => ((physical_hartree_self_consistent hν hg he hs).1 j).1.le) (show (0:ℝ) ∈ Set.Icc (0:ℝ) 1 by simp)
    (decodeEnergy U⁻¹ (Pi.single i 1)) hf
  simp_rw [static_law_harmonic,harmonic_static_score] at e
  exact e.symm

end
end SlabHeat3D
