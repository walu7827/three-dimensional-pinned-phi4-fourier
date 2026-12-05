import SlabHeat3D.TrueForceUncut
import SlabHeat3D.ClockFixedWindow
import SlabHeat3D.FaceShortReturn
import SlabHeat3D.PacketShortReturn
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate Matrix
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000

open Fin.CommRing Matrix ProbabilityTheory
variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
variable {ν : ℝ}

open scoped SchwartzMap

variable {ε : ℕ → ℝ} (p : 0<ν) (he : ∀ n,0≤ε n)

local notation "H" => Lp ℂ 2 (cellLaw.prod waveLaw)
variable {B : ℝ}

variable {ℓ R : ℝ} (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (hr : 0≤R) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤R*m n)
include scale hr aspect

/-- R13 (115) at fixed frequency for the fourth-input return from the faces.
The source and the return both use the entire crossing interval. -/
theorem face_true_fourth_limit (hl : 0<ℓ) (hb : 0≤B) (η : ℝ)
    (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1) :
    ∃ z : H,BarePositionAction ν p (fun x => faceImpactSymbol ν ℓ η ℓ x true) z ∧
      TrueFourthLimit (m:=m) p he B η (fun n U => faceHessian U (η/n)) z g := by
  have small := (flight_coupling_limits he scale).1
  obtain ⟨z,a,h⟩ := face_polar_balance p he scale (clock_transverse_growth hr m aspect) hl hb η g hg
  obtain ⟨_,D,e,_,d,w⟩ := return_crossing_window p hb hr (by norm_num : (0:ℝ)≤1/2)
  refine ⟨z,a,true_fourth_limit p he hb small d ?_ h⟩
  filter_upwards [aspect,small.eventually_lt_const e] with n size b
  intro s
  exact w n (m n) size (ε n) (he n) b.le s _ (face_hessian_bound p zero_le_one (he n) s _)

/-- The same replacement for the reflected bulk packet, with the
original 1/n inside bulkHessian. No approximating polynomial remains. -/
theorem packet_true_fourth_limit (hb : 0≤B) (η : ℝ)
    (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
    (f : C(PacketPoint,ℂ)) (hf : MirrorOddSymbol f) :
    ∃ z : H,BarePositionAction ν p (reflectedBulkSymbol ν B η f) z ∧
      TrueFourthLimit (m:=m) p he B η
        (fun n U => bulkHessian U (packetHessian (wrappedWindow g n) f) B (η/n)) z g := by
  have small := (flight_coupling_limits he scale).1
  obtain ⟨z,a,h⟩ := packet_polar_balance p he scale (clock_transverse_growth hr m aspect)
    hb η g hg f hf
  obtain ⟨K,k⟩ := packet_symbol_bounded f.continuous
  obtain ⟨_,D,e,_,d,w⟩ := return_crossing_window p hb hr (mul_nonneg hb (abs_nonneg K))
  refine ⟨z,a,true_fourth_limit p he hb small d ?_ h⟩
  filter_upwards [aspect,small.eventually_lt_const e,wrapped_unit g hg,eventually_gt_atTop 0]
    with n size b unit hn
  intro s
  apply w n (m n) size (ε n) (he n) b.le s
  exact bulk_hessian_bound p zero_le_one (he n) hn s hb (abs_nonneg K)
    (packet_hessian_bound unit f.continuous (abs_nonneg K)
      (fun x hx => (k x hx).trans (le_abs_self K))) (η/n)

end
end SlabHeat3D
