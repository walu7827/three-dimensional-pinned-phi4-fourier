import SlabHeat3D.OrthogonalTwoLegExpansion
import SlabHeat3D.FourthHarmonicDissipation
import SlabHeat3D.TrajectoryGenerator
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

/-- Real phase derivative along a unit energy coordinate. This also
applies to complex polynomials, with the real Fréchet derivative. -/
def energyPartial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : Matrix I I ℝ) (i : J) (f : Ph → E) (x : Ph) :=
  fderiv ℝ f x (decodeEnergy A (Pi.single i 1))

theorem energy_position_partial (f : Ph → ℝ) (x : Ph) (s : I) :
    positionD s f x=(U *ᵥ (fun i => energyPartial U⁻¹ (.inl i) f x)) s := by
  have e := energy_linear_expansion U U⁻¹ (physical_energy_root_inverse hν hg he hs).1
    (fderiv ℝ f x) (Pi.single s 1,0)
  unfold positionD
  rw [←e,Fintype.sum_sum_type]
  simp only [energyChart,Sum.elim_inl,Sum.elim_inr,Matrix.mulVec_single,Pi.zero_apply,
    mul_zero,sum_const_zero,add_zero,Matrix.mulVec,dotProduct]
  apply sum_congr rfl; intro i _
  have h : U i s=U s i := congrArg (fun B => B s i) (forward_root_symmetric hν hg he hs)
  simp [energyPartial,h,mul_comm]

theorem energy_momentum_partial (f : Ph → ℝ) (x : Ph) (s : I) :
    momentumD s f x=energyPartial U⁻¹ (.inr s) f x := by
  have e := energy_linear_expansion U U⁻¹ (physical_energy_root_inverse hν hg he hs).1
    (fderiv ℝ f x) (momentumDirection s)
  rw [Fintype.sum_sum_type] at e
  simpa [energyChart,momentumDirection,Pi.single_apply,mul_ite,energyPartial,momentumD] using e.symm

/-- The transpose in R20 acts on the right gradient. The entry in
row j, column i of C therefore pairs left i with right j. -/
theorem physical_gradient_matrix (a f : Ph → ℝ) (x : Ph) :
    (∑ j,∑ i,energyDriftMatrix U j i *
      (energyPartial U⁻¹ i a x*energyPartial U⁻¹ j f x)) =
    (∑ s,(momentumD s a x*positionD s f x-positionD s a x*momentumD s f x)) -
      (∑ u : Face M,momentumD (left u) a x*momentumD (left u) f x) -
      (∑ u : Face M,momentumD (right u) a x*momentumD (right u) f x) := by
  let da := fun i => energyPartial U⁻¹ i a x
  let df := fun i => energyPartial U⁻¹ i f x
  have cross : (∑ j,(U *ᵥ (fun i => da (.inr i))) j * df (.inl j)) =
      ∑ i,da (.inr i)*(U *ᵥ (fun j => df (.inl j))) i := by
    simp only [Matrix.mulVec,dotProduct,sum_mul,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl; intro i _
    apply sum_congr rfl; intro j _
    have h : U j i=U i j := congrArg (fun B => B i j) (forward_root_symmetric hν hg he hs)
    rw [h]; ring
  have e (j : J) : (∑ i,energyDriftMatrix U j i*(da i*df j)) =
      energyLinearDrift U da j * df j := by
    rw [←energy_drift_matrix_action,Matrix.mulVec,dotProduct,sum_mul]
    simp only [mul_assoc]
  change (∑ j,∑ i,energyDriftMatrix U j i*(da i*df j))=_
  simp_rw [e,energy_position_partial hν hg he hs,energy_momentum_partial hν hg he hs]
  rw [Fintype.sum_sum_type]
  simp only [energyLinearDrift,Sum.elim_inl,Sum.elim_inr,sub_mul,neg_mul,
    sum_sub_distrib,sum_neg_distrib,mul_assoc,cross,
    sum_friction (fun i => da (.inr i)*df (.inr i))]
  dsimp only [da,df]
  ring

end
end SlabHeat3D
