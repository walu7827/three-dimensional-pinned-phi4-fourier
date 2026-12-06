import SlabHeat3D.Low152Adjoint
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "Mat" => Matrix J J ℂ
local notation "Vol" => slabVolume n M
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
open Matrix

private theorem size_flip (X : Mat) : size44 Xᵀ=size44 X :=
  congrArg ((Real.sqrt Vol)⁻¹*·) (row_hs_flip X)

private theorem size_right (X Y : Mat) {d : ℝ} (k : 0≤d) (h : PairBound Y d) :
    size44 (X*Y)≤d*size44 X := by
  unfold size44
  rw [mul_left_comm d]
  exact mul_le_mul_of_nonneg_left
    (row_join_hs X k (row_frame_of_pair k (show PairBound Yᵀ d from pair_transpose h)))
    (by positivity)

private theorem size_left (X Y : Mat) {d : ℝ} (k : 0≤d) (h : PairBound X d) :
    size44 (X*Y)≤d*size44 Y := by
  rw [←size_flip,transpose_mul,←size_flip Y]
  exact size_right _ _ k (pair_transpose h)

/-- The two energy chart changes cost four bounded factors. The
factor two from symmetrization cancels the two adjoint legs. -/
theorem diagonal152_size (X : Mat) :
    siteRMS44 (forceDiagonal U (wick152 U X))≤(1+1/ν)^4*size44 (generator152 U X) := by
  let R := complexChart U⁻¹
  let Y := generator152 U X
  let Z := R*hessian152 U Y*Rᵀ
  have k : 0≤1+1/ν := by positivity
  have h : PairBound R (1+1/ν) := by
    apply matrix_pair_of_action
    exact fun z => coeff_of_square k (array_bound_complex (inverse_chart_bound p zero_le_one a s) z)
  have ht : PairBound Rᵀ (1+1/ν) := pair_transpose h
  have q : rms44 Z≤size44 Z := by
    simpa [rms44,rowGap,rowHS,cLength,cMass,size44] using rms44_compare Z 0
  have t : size44 Z≤(1+1/ν)*((1+1/ν)*((1+1/ν)*((1+1/ν)*(size44 Y+size44 Y)))) := by
    refine (size_right _ _ k ht).trans (mul_le_mul_of_nonneg_left ?_ k)
    refine (size_left _ _ k h).trans (mul_le_mul_of_nonneg_left ?_ k)
    refine (size_right _ _ k h).trans (mul_le_mul_of_nonneg_left ?_ k)
    refine (size_left _ _ k ht).trans (mul_le_mul_of_nonneg_left ?_ k)
    simpa only [size_flip] using size152_add Y Yᵀ
  have e : rms44 Z=2*siteRMS44 (forceDiagonal U (wick152 U X)) := by
    unfold rms44 Z R Y siteRMS44
    simp_rw [diagonal152_adjoint p a s X]
    rw [length_mul]
    norm_num
    ring
  rw [e] at q
  change _≤(1+1/ν)^4*size44 Y
  linarith only [q.trans t]

end
end SlabHeat3D.EulerSum
