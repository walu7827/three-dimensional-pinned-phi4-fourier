import SlabHeat3D.End152Linear
import SlabHeat3D.End152Rank
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
open Matrix

def faceCost152 (ν B d : ℝ) := (1+1/ν)*(12*B*cost152 ν d)*(1+1/ν)

theorem initial152_bound (hp : 0<ε) {A : J → J → ℂ} {B d : ℝ} (hb : 0≤B)
    (k : 0≤d) (h : PairBound A d) (ξ : ℝ) :
    ‖initial152 p a s (B*n) ξ A‖≤ε*faceCost152 ν B d := by
  have t : 0≤B*n := by positivity
  have c := cost152_nonneg ν d
  let D := 6*((B*n-0)*(cost152 ν d*ε))
  have u : 0≤D := by unfold D; rw [sub_zero]; positivity
  have b : PairBound (rawQ152 p a s (Matrix.of A) (B*n) ξ) D :=
    collect152_bound _ (fun v w y z =>
      (q152_bounds p a s hp (A:=Matrix.of A) k h le_rfl t v w y z ξ).1)
  refine (initial152_rank p a s (hessian152_bound p a s u b)).trans ?_
  rw [div_le_iff₀ (by positivity : 0<(n:ℝ)+1)]
  unfold D faceCost152
  nlinarith [show 0≤ε*((1+1/ν)*(12*B*cost152 ν d)*(1+1/ν)) by positivity]

end
end SlabHeat3D.EulerSum
