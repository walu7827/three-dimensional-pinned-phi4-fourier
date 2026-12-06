import SlabHeat3D.Polar206Diagonal
import SlabHeat3D.BareCollisionWidth
import SlabHeat3D.BareClosedRows
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

open scoped Real NNReal ENNReal ComplexConjugate
variable {ν : ℝ} (p : 0<ν)
variable {f : SlabWave → ℂ}

open private approximate_row from SlabHeat3D.BareClosedRows
open private step_neg205 coeff_sym205 from SlabHeat3D.Haar205Even

include p in
/-- Triple convolution in R23 §5 tested against an arbitrary continuous
outer wave. Absolute summability precedes the closed-wave change of variables. -/
theorem cube_test208 (c : Continuous f) (t : ℝ) :
    (∫ k,f k*h205 ν t k ∂waveLaw)=
      ∫ k,f k.1*link205 ν t (0,k.2.1)*link205 ν t (0,k.2.2)*
        link205 ν t (0,lastWave k) ∂freeLaw := by
  let g := link205 ν t
  let F := fun x : PacketPoint => f x.2
  have a : Continuous (fun k : SlabWave => g (0,k)) := (link_cont205 p).curry_right (x:=t)
  obtain ⟨K,kp,A,b⟩ := approximate_row (f:=F) 0 c
  obtain ⟨L,lp,D,d⟩ := approximate_row (f:=g) 0 a
  have r : RowApprox 0 (K+L) A F :=
    ⟨b.1,fun n k => (b.2.1 n k).trans (le_add_of_nonneg_right lp),b.2.2⟩
  have v : RowApprox 0 (K+L) D g :=
    ⟨d.1,fun n k => (d.2.1 n k).trans (le_add_of_nonneg_left kp),d.2.2⟩
  refine Eq.trans ?_ (closed_limit (add_nonneg kp lp) r v v v).2
  let z := fun h => localCoefficient g 0 h
  let u := fun h k => f k*(stepWave h k*z h^3)
  have i (h) : Integrable (u h) waveLaw :=
    (show Continuous (u h) by unfold u stepWave; fun_prop).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have sum : Summable (fun h => ∫ k,‖u h k‖ ∂waveLaw) := by
    have q := (cube_sum205 (f:=g) a (by positivity : 0≤1/ν^2) (link_bound205 p t) 0).norm
    simp only [norm_mul,wave_unit205,one_mul] at q
    simp only [u,norm_mul,wave_unit205,one_mul,integral_mul_const]
    exact q.mul_left _
  change (∫ k,f k*(∑' h,stepWave h k*z h^3) ∂waveLaw)=_
  simp_rw [←tsum_mul_left]
  rw [←integral_tsum_of_summable_integral_norm i sum,localFour,
    ←(Equiv.neg RelativeStep).tsum_eq (fun h => localCoefficient F 0 h*z h*z h*z h)]
  refine tsum_congr fun h => ?_
  have e : z (-h)=z h := (coeff_sym205 p t h).1
  change (∫ k,u h k ∂waveLaw)=localCoefficient F 0 (-h)*z (-h)*z (-h)*z (-h)
  rw [e]
  simp only [localCoefficient,u,←mul_assoc,integral_mul_const,step_neg205,
    starRingEnd_self_apply,F]
  ring

end
end SlabHeat3D.EulerSum
