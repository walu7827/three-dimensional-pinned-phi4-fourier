import SlabHeat3D.Haar205Multiplier
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

open scoped ComplexConjugate
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "G" => Matrix J J ℝ

private theorem pair_mass205 {r : ℝ} (A : Matrix Bool Bool ℂ) (a : ∀ i j,‖A i j‖≤r)
    (v : Bool → ℂ) : cMass (fun i => ∑ j,A i j*v j)≤(2*r)^2*cMass v := by
  have u (i : Bool) : ‖∑ j,A i j*v j‖^2≤(r*‖v true‖+r*‖v false‖)^2 := by
    apply pow_le_pow_left₀ (norm_nonneg _)
    refine (norm_sum_le _ _).trans ?_
    rw [Fintype.sum_bool,norm_mul,norm_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right (a i _) (norm_nonneg _))
      (mul_le_mul_of_nonneg_right (a i _) (norm_nonneg _))
  unfold cMass
  rw [Fintype.sum_bool,Fintype.sum_bool]
  refine (add_le_add (u true) (u false)).trans ?_
  nlinarith only [sq_nonneg (r*‖v true‖-r*‖v false‖)]

/-- The grid volume cancels on the two sides of Parseval, before the
operator is inserted in an arbitrary leg of the tensor. -/
theorem multiplier_norm205 {r : ℝ} (hr : 0≤r) (A : G)
    (F : SlabGrid n M → Matrix Bool Bool ℂ)
    (a : ∀ v k i,gridPair (complexStiffness A *ᵥ v) k i=∑ j,F k i j*gridPair v k j)
    (b : ∀ k i j,‖F k i j‖≤r) : ‖A‖≤2*r := by
  have c (v : J → ℂ) : cLength (complexStiffness A *ᵥ v)≤2*r*cLength v := by
    apply coeff_of_square (by positivity)
    change cMass _≤_
    apply le_of_mul_le_mul_left _ (slab_volume_pos (n:=n) (M:=M))
    rw [←grid_pair_energy,mul_left_comm (slabVolume n M),←grid_pair_energy,mul_sum]
    refine sum_le_sum fun k _ => ?_
    rw [funext (a v k)]
    exact pair_mass205 _ (b k) _
  rw [l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  change ‖toLpLin 2 2 A x‖≤_
  rw [toLpLin_apply,EuclideanSpace.norm_eq,EuclideanSpace.norm_eq]
  have w := c (fun i => (x.ofLp i:ℂ))
  simpa only [cLength,cMass,mulVec,dotProduct,complexStiffness,Matrix.map_apply,
    Complex.ofRealHom_eq_coe,←Complex.ofReal_mul,←Complex.ofReal_sum,Complex.norm_real,WithLp.ofLp_toLp] using w

end
end SlabHeat3D.EulerSum
