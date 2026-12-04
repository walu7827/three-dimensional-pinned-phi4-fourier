import SlabHeat3D.HarmonicMoments
import SlabHeat3D.EnergyChartMatrix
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
local notation "ρ" => referenceGibbs U
local notation "v" => hartreeProfile n M hν hg he hs
local notation "TG" => Function.HasTemperateGrowth
variable {α : Type*} [DecidableEq α] {s : Finset α}

open Matrix

def harmonicVector (B : Matrix I I ℝ) (f : Ph →L[ℝ] ℝ) :=
  ∑ j : J,f (decodeEnergy B⁻¹ (Pi.single j 1)) • decodeEnergy B⁻¹ (Pi.single j 1)

theorem harmonic_linear_parts (f : Ph →L[ℝ] ℝ) {p : Ph → ℝ} (hp : TG p) :
    (∫ x,p x*f x ∂ρ)=(∫ x,fderiv ℝ p x (harmonicVector U f) ∂ρ) := by
  have e (x : Ph) : fderiv ℝ (staticEnergy ν g ε v 0) x (harmonicVector U f)=f x := by
    simp only [harmonicVector,map_sum,map_smul,smul_eq_mul,harmonic_static_score]
    exact energy_linear_expansion U U⁻¹ (physical_energy_root_inverse hν hg he hs).1 f x
  have h := static_parts hν hg he v
    (fun i => ((physical_hartree_self_consistent hν hg he hs).1 i).1.le)
    (show (0:ℝ) ∈ Set.Icc 0 1 by simp) (harmonicVector U f) hp
  simp_rw [static_law_harmonic,e] at h
  exact h.symm

def siteLeg (i : I) := energyLeg (1 : Matrix I I ℝ) (.inl i)

theorem site_leg_apply (i : I) (x : Ph) : siteLeg i x=x.1 i := by
  change (1 *ᵥ x.1) i=_
  rw [one_mulVec]

theorem site_leg_decode (B : Matrix I I ℝ) (i : I) (j : J) :
    siteLeg i (decodeEnergy B (Pi.single j 1))=chartEntry B (.inl i) j := by
  rw [site_leg_apply]
  change (B *ᵥ (fun t => (Pi.single j 1 : J → ℝ) (.inl t))) i=_
  cases j <;> simp [mulVec,dotProduct,Pi.single_apply,chartEntry]

theorem harmonic_vector_energy (f : Ph →L[ℝ] ℝ) (a : J) :
    energyLeg U a (harmonicVector U f)=f (decodeEnergy U⁻¹ (Pi.single a 1)) := by
  have e (j : J) : energyLeg U a (decodeEnergy U⁻¹ (Pi.single j 1))=
      (Pi.single j 1 : J → ℝ) a :=
    congrFun (chart_decode_energy U U⁻¹ (physical_energy_root_inverse hν hg he hs).2.1
      (Pi.single j 1)) a
  simp only [harmonicVector,map_sum,map_smul,smul_eq_mul,e,Pi.single_apply]
  simp

theorem harmonic_site_variance (i : I) :
    siteLeg i (harmonicVector U (siteLeg i))=v i := by
  have t := (physical_energy_root_inverse (n:=n) (M:=M) hν hg he hs).2.2
  have sym (j : I) : U⁻¹ i j=U⁻¹ j i :=
    congrArg (fun A : Matrix I I ℝ => A j i) t
  have sq : U⁻¹*U⁻¹=(hartreeMatrix ν g ε v)⁻¹ := by
    rw [←Matrix.mul_inv_rev,physical_energy_root_square]
    rfl
  rw [(physical_hartree_self_consistent hν hg he hs).2.1 i,←sq,harmonicVector,map_sum]
  conv_rhs => rw [Matrix.mul_apply]
  simp only [map_smul,smul_eq_mul,site_leg_decode,Fintype.sum_sum_type,
    chartEntry,mul_zero,sum_const_zero,add_zero]
  exact sum_congr rfl (fun j _ => congrArg (U⁻¹ i j * ·) (sym j))

end
end SlabHeat3D
