import SlabHeat3D.Bulk205Roots
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

variable {n M : ℕ} [NeZero M] {ν : ℝ} (p : 0<ν)
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "G" => Matrix J J ℝ

open NormedSpace

include p in
theorem rotation_deriv205 (t : ℝ) :
    HasDerivAt (fun v => (bareRotation ν v : G)ᵀ)
      ((bareRotation ν t)ᵀ*(bareSpin ν)ᵀ) t := by
  rw [←transpose_mul]
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  have h := hasDerivAt_pi.mp (bare_rotation_deriv p (Pi.single i 1 : J → ℝ) t) j
  simp only [mulVec_single_one,Matrix.col] at h
  exact h

include p in
/-- The coefficient flow of the undamped periodic board. Transposition
matters here since the last factor in (203) is the adjoint. -/
theorem rotation205 (T : ℝ) :
    (bareRotation ν T : G)ᵀ=exp (T • (bareSpin ν)ᵀ) := by
  let A := (bareSpin ν : G)ᵀ
  let F := fun t : ℝ => (bareRotation ν t : G)ᵀ*exp ((T-t) • A)
  have d (t : ℝ) : HasDerivAt F 0 t := by
    have v := (hasDerivAt_exp_smul_const' A (T-t)).scomp t
      ((hasDerivAt_const t T).sub (hasDerivAt_id' t))
    apply ((rotation_deriv205 (n:=n) (M:=M) p t).mul v).congr_deriv
    simp [A,mul_assoc]
  have h := is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt)
    (fun t => (d t).deriv) T 0
  simpa [F,A,bare_rotation_zero p] using h

end
end SlabHeat3D.EulerSum
