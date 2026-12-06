import SlabHeat3D.Double148Limit
import SlabHeat3D.Double148Linear
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192

variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
variable {ν ℓ : ℝ} (p : 0<ν) {ε : ℕ → ℝ} (a : ∀ n,0≤ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
local notation "W" => fun n (s : 3*ε n<ν^4) => hartreeEnergyRoot n (m n) p zero_le_one (a n) s
variable {B : ℝ} {L : ℕ → ℝ} (lo : ∀ n,0≤L n) (hi : ∀ᶠ n in atTop,L n≤B*n)
variable {D : ℝ} (hd : 0≤D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤D*m n)
variable (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)

include scale lo hi
theorem faceDouble148 {α δ : ℝ} (ha : 0<α) (d : 0<δ) (h : δ≤B) :
    Fades128 (fun n η => faceAngularDensity n (α*ε n^2) δ B η*
      boardDouble148 (m:=m) p a L B (fun n V η => faceHessian V (η/n)) n η) := by
  obtain ⟨K,_,b⟩ := face_density_sequence ha d h ε scale
  have iw := (integrable_one_add_norm (by norm_num) :
    Integrable (fun η : ℝ => (1+‖η‖)^(-((2:ℕ):ℝ)))).const_mul K
  refine weightedDouble148 p a scale lo hi (d.le.trans h) (fun n V η => faceHessian V (η/n))
    ?_ (by norm_num : (0:ℝ)≤1/2)
    (Eventually.of_forall fun n s _ => face_hessian_bound p zero_le_one (a n) s _)
    (fun n => (b n).1) iw ?_
  · intro n s i j
    let V := W n s
    have z : faceTimeHessian V=transportedHessian V faceInitial := (funext (transport_face V)).symm
    change Measurable (fun η : ℝ => faceHessian V (η/n) i j)
    simp_rw [←integrated_face,z]
    exact return_matrix_measurable _ _ (transport_cont V faceInitial) i j
  · intro n η
    refine (mul_le_mul_of_nonneg_right ((b n).2.2 η) (by positivity : 0≤1+|η|)).trans_eq ?_
    rw [Real.rpow_neg (by positivity),Real.rpow_natCast,Real.norm_eq_abs]
    field_simp

include hd aspect hg
theorem packetDouble148 (hb : 0≤B) (f : C(PacketPoint,ℂ)) (hf : MirrorOddSymbol f)
    (β : 𝓢(ℝ,ℂ)) :
    Fades128 (fun n η => β η*boardDouble148 (m:=m) p a L B (fun n V η =>
      bulkHessian V (packetHessian (wrappedWindow g n) f) B (η/n)) n η) := by
  obtain ⟨d,k,b,_⟩ := smooth_bulk_tail p hd hb ε m a scale aspect g hg f hf
  have iw : Integrable (fun η : ℝ => ‖β η‖*(1+|η|)) := by
    simpa only [Pi.add_def,pow_one,Real.norm_eq_abs,mul_add,mul_one,mul_comm,add_mul,one_mul]
      using β.integrable.norm.add (β.integrable_pow_mul volume 1)
  refine weightedDouble148 (m:=m) (b:=fun _ η => β η) p a scale lo hi hb (fun n V η =>
    bulkHessian V (packetHessian (wrappedWindow g n) f) B (η/n))
    ?_ k ?_ (fun _ => β.integrable) iw (fun _ _ => le_rfl)
  · intro n s
    exact return_matrix_measurable _ _ (bulk_time_cont (W n s) (packetHessian (wrappedWindow g n) f))
  · filter_upwards [b] with n h
    intro s η
    let X := Matrix.of (bulkHessian (W n s) (packetHessian (wrappedWindow g n) f) B (η/n))
    have v : ‖energyOp X‖≤d := h.choose_spec η
    exact row_frame_pair (frame44_op (A:=X) v)

end
end SlabHeat3D.EulerSum
