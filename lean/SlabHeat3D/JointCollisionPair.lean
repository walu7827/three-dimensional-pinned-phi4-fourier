import SlabHeat3D.JointCollision
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal Matrix SchwartzMap InnerProductSpace ComplexConjugate Interval ContDiff
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000

local notation "H" => Lp ℂ 2 (cellLaw.prod waveLaw)
local notation "K" => Lp ℂ 2 waveLaw

variable {ν : ℝ} (p : 0<ν)

private theorem wave_exchange (f y : K) :
    (∫ k,(bareCollisionOperator ν p f) k*y k ∂waveLaw)=
      ∫ k,f k*(bareCollisionOperator ν p y) k ∂waveLaw := by
  have a := bare_operator_form p (Lp.memLp y) (Lp.memLp f)
  have b := bare_operator_form p (Lp.memLp f) (Lp.memLp y)
  rw [Lp.toLp_coeFn] at a b
  have eq : regularCollisionForm ν p y f=regularCollisionForm ν p f y := by
    unfold regularCollisionForm
    congr 1
    apply integral_congr_ae
    exact ae_of_all _ fun k => by simp only [mul_comm (collisionDifference ν y k)]
  rw [b,←eq,←a]
  exact integral_congr_ae (ae_of_all _ fun k => mul_comm _ _)

private theorem joint_slice_ae (f : H) :
    ∀ᵐ X ∂cellLaw,(fun k => jointCollision p f (X,k)) =ᵐ[waveLaw]
      ⇑(bareCollisionOperator ν p (waveSlices f X)) := by
  have e : waveSlices (jointCollision p f)=
      (bareCollisionOperator ν p).compLpL 2 cellLaw (waveSlices f) :=
    waveSliceEquiv.apply_symm_apply _
  have t := wave_slices_ae (jointCollision p f)
  rw [e] at t
  filter_upwards [t,(bareCollisionOperator ν p).coeFn_compLpL (waveSlices f)] with X u v
  rw [v] at u
  exact u.symm

/-- Move A₃ to the response slot in (116) using the bilinear
resonance form. No complex conjugation enters this exchange. -/
theorem joint_collision_exchange (f y : H) :
    responsePair (jointCollision p f) y=responsePair f (jointCollision p y) := by
  unfold responsePair
  rw [integral_prod _ ((Lp.memLp _).integrable_mul (Lp.memLp _)),
    integral_prod _ ((Lp.memLp _).integrable_mul (Lp.memLp _))]
  apply integral_congr_ae
  filter_upwards [joint_slice_ae p f,joint_slice_ae p y,wave_slices_ae f,wave_slices_ae y]
    with X a b u v
  exact (integral_congr_ae (a.mul v.symm)).trans
    ((wave_exchange p _ _).trans (integral_congr_ae (u.mul b.symm)))

end
end SlabHeat3D
