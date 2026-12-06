import SlabHeat3D.Transfer44Tail
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing ProbabilityTheory
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192

variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
variable {ν ℓ : ℝ} (p : 0<ν) {ε : ℕ → ℝ} (a : ∀ n,0≤ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
include scale
variable {D B : ℝ} (hd : 0≤D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤D*m n)
include hd aspect

theorem r14_125_position_face (hb : 0<B) (hl : 0<ℓ) :
    PositionTail44 (m:=m) p a B (fun _ V ξ => Matrix.of (faceHessian V ξ)) := by
  apply transfer44_tail p a scale hd aspect hl hb.le _ (show (0:ℝ)≤1/2 by norm_num)
  · have z := (flight_coupling_limits a scale).1.const_mul 3
    rw [mul_zero] at z
    filter_upwards [z.eventually_lt_const (pow_pos p 4)] with n s
    exact ⟨s,fun η => face_hessian_bound p zero_le_one (a n) s (η/n)⟩
  · intro x b s v η
    exact ⟨3,transfer44_face p b s v hl (clock_transverse_growth hd m aspect) η⟩

theorem r14_125_position_packet (hb : 0<B) (hl : 0<ℓ)
    (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1) (f : C(PacketPoint,ℂ)) (hf : MirrorOddSymbol f) :
    PositionTail44 (m:=m) p a B (fun n V ξ => Matrix.of
      (bulkHessian V (packetHessian (wrappedWindow g n) f) B ξ)) := by
  obtain ⟨K,k,b,_⟩ := smooth_bulk_tail p hd hb.le ε m a scale aspect g hg f hf
  apply transfer44_tail p a scale hd aspect hl hb.le _ k
  · filter_upwards [b] with n w
    obtain ⟨s,r⟩ := w
    exact ⟨s,fun η => row_frame_pair (frame44_op (r η))⟩
  · intro x y s v η
    obtain ⟨H,r⟩ := transfer44_bulk p y s v hd hb.le aspect g hg f hf
    exact ⟨H,r η⟩

end
end SlabHeat3D.EulerSum
