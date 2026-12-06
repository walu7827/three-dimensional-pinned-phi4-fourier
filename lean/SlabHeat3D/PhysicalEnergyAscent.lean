import SlabHeat3D.EnergyPolynomialRealization
import SlabHeat3D.CubicTensorBound

namespace SlabHeat3D
open MeasureTheory Function Matrix
open scoped Matrix BigOperators
noncomputable section
variable {n M : ℕ} [NeZero M] {ν g ε : ℝ}
local notation "Idx" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Ph" => Phase n M
local notation "G" => gibbs n M ν g ε
variable (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε) (hs : 3*ε<ν^4)

/-- S20 O₂ in the specified positive energy coordinates. -/
def physicalO2 (C : Matrix J J ℝ) : Ph → ℝ :=
  centeredEnergyQuadratic ν g ε (hartreeEnergyRoot n M hν hg hε hs) C

/-- S20 O₄, the genuine Gibbs orthogonalization of the evaluated
homogeneous quartic, using the same fixed Hartree coordinates. -/
def physicalO4 (F : FourSlots J → ℝ) : Lp ℝ 2 G :=
  let U := hartreeEnergyRoot n M hν hg hε hs
  gibbsGradeProjection hν hg hε 2 ((physical_trial_L2 hν hg hε (energy_quartic_poly U F).temperate).toLp (energyQuartic U F))

theorem physical_O2_exact_grade (C : Matrix J J ℝ) : GibbsEvenGrade ν g ε 1 (physicalO2 hν hg hε hs C) :=
  physical_energy_quadratic_grade hν hg hε _ C

/-- The coefficient operator in the paper realized in the full physical
fourth Gibbs grade, with both the minus sign and the transit-time n ε. -/
theorem physical_energy_quadratic_ascent (C : Matrix J J ℝ) (sym : ∀ a b,C a b=C b a) :
    let U := hartreeEnergyRoot n M hν hg hε hs
    let f := physicalO2 hν hg hε hs C
    let K := (physical_trial_L2 hν hg hε (physical_transitK_degree ν g ε
      (physical_O2_exact_grade hν hg hε hs C).1).temperate).toLp (transitK ν g ε f)
    gibbsGradeProjection hν hg hε 2 K=(-(n:ℝ)*ε) • physicalO4 hν hg hε hs (energyR2 U⁻¹ C) := by
  intro U f K
  let R := energyR2 U⁻¹ C
  have hp := (physical_O2_exact_grade hν hg hε hs C).1
  have hq := physical_trial_L2 hν hg hε (energy_quartic_poly U R).temperate
  have hv := physical_trial_L2 hν hg hε (physical_quartic_ascent_degree hp).temperate
  have e : hq.toLp (energyQuartic U R)= -hv.toLp (quarticAscent f) := by
    apply (MemLp.toLp_eq_toLp_iff hq hv.neg).mpr
    exact ae_of_all _ (congrFun (physical_R2_polynomial_sign ν g ε U U⁻¹
      (physical_energy_root_inverse hν hg hε hs).1 C sym))
  have h := physical_quadratic_fourth_ascent hν hg hε hp
  change gibbsGradeProjection hν hg hε 2 K=(-(n:ℝ)*ε) • gibbsGradeProjection hν hg hε 2 (hq.toLp (energyQuartic U R))
  rw [e,map_neg,neg_mul,neg_smul,smul_neg,neg_neg]; exact h

end
end SlabHeat3D
