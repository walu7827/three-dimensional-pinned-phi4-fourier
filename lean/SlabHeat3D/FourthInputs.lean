import SlabHeat3D.FourthWeighted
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

include scale
variable {D B : ℝ} (hd : 0≤D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤D*m n)
include hd aspect

variable (hl : 0<ℓ)
include hl

theorem fourth_face {α δ : ℝ} (ha : 0<α) (d : 0<δ) (h : δ≤B) :
    Fades128 (fun n η => faceAngularDensity n (α*ε n^2) δ B η*
      boardFourth (m:=m) p a B (fun n V η => faceHessian V (η/n)) n η) := by
  obtain ⟨K,_,b⟩ := face_density_sequence ha d h ε scale
  have hb := d.trans_le h
  have iw := (integrable_one_add_norm (by norm_num) :
    Integrable (fun η : ℝ => (1+‖η‖)^(-((2:ℕ):ℝ)))).const_mul K
  refine fourth_weighted p a scale hb.le (fun _ V ξ => faceHessian V ξ) ?_
    (fun n => (b n).1) iw ?_ (r14_122_face p a scale hd aspect ha d h)
    (r14_read44_face p a scale hd aspect hb hl)
  · intro n s
    let V := W n s
    refine ⟨?_,fun η => ⟨face_hessian_symmetric _ _,face_hessian_mirror p (a n) s _⟩⟩
    intro i j
    have z : faceTimeHessian V=transportedHessian V faceInitial := (funext (transport_face V)).symm
    change Measurable (fun η : ℝ => faceHessian V (η/n) i j)
    simp_rw [←integrated_face,z]
    exact return_matrix_measurable _ _ (transport_cont V faceInitial) i j
  · intro n η
    refine (mul_le_mul_of_nonneg_right ((b n).2.2 η) (by positivity : 0≤1+|η|)).trans_eq ?_
    rw [Real.rpow_neg (by positivity),Real.rpow_natCast,Real.norm_eq_abs]
    field_simp

theorem fourth_packet (hb : 0<B) (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
    (f : C(PacketPoint,ℂ)) (hf : MirrorOddSymbol f) (β : 𝓢(ℝ,ℂ)) :
    Fades128 (fun n η => β η*boardFourth (m:=m) p a B (fun n V η =>
      bulkHessian V (packetHessian (wrappedWindow g n) f) B (η/n)) n η) := by
  have iw : Integrable (fun η : ℝ => ‖β η‖*(1+|η|)) := by
    simpa only [Pi.add_def,pow_one,Real.norm_eq_abs,mul_add,mul_one,mul_comm,add_mul,one_mul]
      using β.integrable.norm.add (β.integrable_pow_mul volume 1)
  refine fourth_weighted p a scale hb.le (fun n V ξ =>
    bulkHessian V (packetHessian (wrappedWindow g n) f) B ξ) ?_
    (fun _ => β.integrable) iw (fun _ _ => le_rfl)
    (r14_122_packet p a scale hd aspect hb.le g hg f.continuous β)
    (r14_read44_packet p a scale hd aspect hb hl g hg f hf)
  intro n s
  exact ⟨return_matrix_measurable _ _ (bulk_time_cont (W n s) _),
    fun _ => ⟨bulk_hessian_symmetric (packet_odd_symmetric _) _ _ _,
      polar_bulk_mirror p (a n) s _ _ _ _⟩⟩

end
end SlabHeat3D.EulerSum
