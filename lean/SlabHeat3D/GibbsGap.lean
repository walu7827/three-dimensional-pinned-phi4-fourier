import SlabHeat3D.ReferenceDensity
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open ProbabilityTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

def tiltEnergy (ε : ℝ) (c q : Field n M) : ℝ :=
  ∑ i, ε/4*(6*c i*q i^2-q i^4)

theorem tilt_upper {ε : ℝ} (he : 0≤ε) (c q : Field n M) :
    tiltEnergy ε c q ≤ ∑ i, ε/4*(9*c i^2) := by
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  nlinarith only [sq_nonneg (q i^2-3*c i)]

theorem energy_gap (ν g ε : ℝ) (c : Field n M) (x : Phase n M) :
    (x.1 ⬝ᵥ (hartreeMatrix ν g ε c *ᵥ x.1)+x.2 ⬝ᵥ x.2)/2 -
      hamiltonian ν g ε x.1 x.2=tiltEnergy ε c x.1 := by
  have a := physical_harmonic_stiffness_energy ν g x.1
  rw [hartree_bilinear] at a
  have b : (∑ i, (ν^2+3*ε*c i)*x.1 i*x.1 i)=
      (∑ i, ν^2*x.1 i*x.1 i)+(∑ i, 3*ε*c i*x.1 i^2) := by
    rw [←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have d : potential ν g ε x.1=potential ν g 0 x.1+∑ i, ε*x.1 i^4/4 := by
    simp only [potential,zero_mul,zero_div,add_zero,Finset.sum_add_distrib]
    ring
  have e : tiltEnergy ε c x.1=(∑ i, 3*ε*c i*x.1 i^2)/2-∑ i, ε*x.1 i^4/4 := by
    rw [tiltEnergy,Finset.sum_div,←Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have p : (∑ i, x.2 i^2/2)=(x.2 ⬝ᵥ x.2)/2 := by
    simp only [dotProduct,sq,Finset.sum_div]
  simp only [mul_zero,zero_mul,add_zero] at a
  rw [hartree_bilinear,b,hamiltonian,p,d,e]
  linarith only [a]

variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg he hs
local notation "H₀" => physicalHartree n M hν hg he hs

local notation "C₀" => hartreeProfile n M hν hg he hs

def prepRatio (x : Phase n M) : ℝ :=
  (partition n M ν g ε * ((U).det*((√(2*Real.pi))⁻¹)^(2*Fintype.card I)))⁻¹ *
    Real.exp (tiltEnergy ε C₀ x.1)

theorem prep_ratio_pos (x : Phase n M) : 0<prepRatio hν hg he hs x := by
  have d : 0<(U).det := (physical_energy_root_posDef hν hg he hs).det_pos
  have p : 0<partition n M ν g ε := partition_pos hν hg he
  unfold prepRatio
  positivity

theorem prep_ratio_continuous : Continuous (prepRatio (n:=n) (M:=M) hν hg he hs) := by
  unfold prepRatio tiltEnergy
  fun_prop

theorem prep_ratio_bound (x : Phase n M) :
    prepRatio hν hg he hs x ≤
      (partition n M ν g ε * ((U).det*((√(2*Real.pi))⁻¹)^(2*Fintype.card I)))⁻¹ *
        Real.exp (∑ i, ε/4*(9*C₀ i^2)) := by
  have d : 0<(U).det := (physical_energy_root_posDef hν hg he hs).det_pos
  have p : 0<partition n M ν g ε := partition_pos hν hg he
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (tilt_upper he C₀ x.1)) (by positivity)


end
end SlabHeat3D
