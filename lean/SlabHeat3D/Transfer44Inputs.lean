import SlabHeat3D.Opposite44Translations
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing ProbabilityTheory
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192

variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
local notation "Iₙ" => fun n => Site n (m n)
local notation "Jₙ" => fun n => SlabCoord (Iₙ n)
local notation "Sqₙ" => fun n => Matrix (Jₙ n) (Jₙ n) ℂ
local notation "vol" => fun n => slabVolume n (m n)

/-- The actual fixed translations in (51) are needed to act on the two
moving packets. Retain their coefficients in addition to the HS bound. -/
def translates44 (A : ∀ n,Sqₙ n) (K : ℝ) : Prop :=
  0≤K ∧ ∀ d : ℝ,0<d → ∃ (ι : Type) (_ : Fintype ι) (P : ι → SlabMode),
    ∀ᶠ n in atTop,RowHSApprox (vol n) (A n) (board44 P) K d

variable {ν ℓ : ℝ} (p : 0<ν) {ε : ℕ → ℝ} (a : ∀ n,0≤ε n)
    (s : ∀ n,3*ε n<ν^4) (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
local notation "W" => fun n => hartreeEnergyRoot n (m n) p zero_le_one (a n) (s n)
include scale

theorem transfer44_face (hl : 0<ℓ) (hm : Tendsto m atTop atTop) (η : ℝ) :
    translates44 (fun n => Matrix.of (faceHessian (W n) (η/n))) 3 := by
  refine ⟨by norm_num,fun d hd => ?_⟩
  have z := (face_fejer_energy_limit p ℓ η ℓ).sqrt
  rw [Real.sqrt_zero] at z
  obtain ⟨j,h⟩ := (z.eventually_lt_const hd).exists
  refine ⟨_,inferInstance,faceFejer ν ℓ η ℓ j,?_⟩
  have t := (source_face_hs p a s scale hl hm η (faceFejer ν ℓ η ℓ j)).sqrt
  filter_upwards [t.eventually_lt_const h,
    physical_quantized_eventually p ℓ η ℓ j m (by norm_num : (2:ℝ)<3)] with n e b
  refine ⟨by norm_num,row_frame_of_pair (by norm_num) (matrix_pair_mono
    (face_hessian_bound p zero_le_one (a n) (s n) (η/n)) (by norm_num)),?_,?_⟩
  · intro x
    simpa only [mul_comm] using b x
  · exact (short_square_gap _ _).le.trans e.le

theorem transfer44_bulk {L B : ℝ} (hl : 0≤L) (hb : 0≤B)
    (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤L*m n)
    (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1) (f : C(PacketPoint,ℂ)) (hf : MirrorOddSymbol f) :
    ∃ K : ℝ,∀ η : ℝ,translates44 (fun n => Matrix.of
      (bulkHessian (W n) (packetHessian (wrappedWindow g n) f) B (η/n))) K := by
  obtain ⟨K,k,b,h⟩ := smooth_bulk_tail p hl hb ε m a scale aspect g hg f hf
  refine ⟨K,fun η => ⟨k,fun d hd => ?_⟩⟩
  obtain ⟨_,qbound,_,u⟩ := h η
  obtain ⟨j,r⟩ := (u d hd).exists
  refine ⟨_,inferInstance,bulkFejer ν B η f j,?_⟩
  filter_upwards [b,qbound j,r] with n l o e
  obtain ⟨_,l⟩ := l
  obtain ⟨_,e⟩ := e
  exact ⟨k,frame44_op (l η),frame44_op o,(short_square_gap _ _).le.trans e.le⟩

end
end SlabHeat3D.EulerSum
