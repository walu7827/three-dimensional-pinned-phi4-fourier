import SlabHeat3D.Read192Product
namespace SlabHeat3D.EulerSum
open Finset Set Matrix Filter NormedSpace
open scoped Matrix Topology Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "Mat" => Matrix S S ℝ
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "J" => SlabCoord S
local notation "PhaseMat" => Matrix J J ℝ

/-- Pass from the original coefficient flow on functions to the matrix
exponential. This identification lets the series estimate use the Euclidean
operator norm independently of the norm used to define the original flow. -/
theorem coefficient_exp192 (B : Mat) (t : ℝ) :
    (coefficientEntry B t : PhaseMat)=NormedSpace.exp (t • (energyDriftMatrix B)ᵀ) := by
  let L : PhaseMat →ₗ[ℝ] ((J → ℝ) →L[ℝ] (J → ℝ)) :=
    LinearMap.toContinuousLinearMap.toLinearMap.comp Matrix.toLinAlgEquiv'.toLinearMap
  let R : PhaseMat →+* ((J → ℝ) →L[ℝ] (J → ℝ)) :=
    { toFun := L
      map_zero' := L.map_zero
      map_add' := L.map_add
      map_one' := by
        apply ContinuousLinearMap.ext
        intro x
        change (1 : PhaseMat) *ᵥ x=x
        exact one_mulVec x
      map_mul' := by
        intro A D
        apply ContinuousLinearMap.ext
        intro x
        change (A*D) *ᵥ x=A *ᵥ D *ᵥ x
        rw [mulVec_mulVec] }
  have e := NormedSpace.map_exp_of_mem_ball (𝕂:=ℝ) R L.continuous_of_finiteDimensional
    (t • (energyDriftMatrix B)ᵀ) ((expSeries_radius_eq_top ℝ PhaseMat).symm ▸ edist_lt_top _ _)
  change L _=NormedSpace.exp (L (t • (energyDriftMatrix B)ᵀ)) at e
  rw [map_smul] at e
  ext i j
  have b := congrArg (fun f : (J → ℝ) →L[ℝ] (J → ℝ) => f (Pi.single j 1) i) e
  change (NormedSpace.exp (t • (energyDriftMatrix B)ᵀ) *ᵥ Pi.single j 1) i=
    coefficientEntry B t i j at b
  rw [mulVec_single_one] at b
  exact b.symm

end
end SlabHeat3D.EulerSum
