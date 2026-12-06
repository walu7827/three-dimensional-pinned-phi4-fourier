import SlabHeat3D.Return44Finite
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter
open scoped Matrix ComplexConjugate Topology Interval
open PacketTopology ProbabilityTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {n M k : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "Sq" => Matrix J J ℂ
set_option synthInstance.maxSize 8192

variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]

open scoped SchwartzMap
theorem frame44_op {A : Sq} {K : ℝ} (h : ‖energyOp A‖≤K) : ReturnFrame A K := by
  intro z
  simpa only [mul_comm] using
    (energy_op_action A z).trans (mul_le_mul_of_nonneg_right h (coeff_nonneg z))

variable {ν ℓ : ℝ} (p : 0<ν) {ε : ℕ → ℝ} (a : ∀ n,0≤ε n)
  (s : ∀ n,3*ε n<ν^4) (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
local notation "W" => fun n => hartreeEnergyRoot n (m n) p zero_le_one (a n) (s n)
include scale

theorem finite44_face (hl : 0<ℓ) (hm : Tendsto m atTop atTop) (η : ℝ) :
    Finite44 (fun n => Matrix.of (faceHessian (W n) (η/n))) 3 := by
  refine ⟨by norm_num,fun d hd => ?_⟩
  have z := (face_fejer_energy_limit p ℓ η ℓ).sqrt
  rw [Real.sqrt_zero] at z
  obtain ⟨j,h⟩ := (z.eventually_lt_const hd).exists
  refine ⟨_,_,face_blocks ν ℓ η ℓ j,?_⟩
  have t := (source_face_hs p a s scale hl hm η (faceFejer ν ℓ η ℓ j)).sqrt
  filter_upwards [t.eventually_lt_const h,
    physical_quantized_eventually p ℓ η ℓ j m (by norm_num : (2:ℝ)<3)] with n e b
  refine ⟨by norm_num,row_frame_of_pair (by norm_num) (matrix_pair_mono
    (face_hessian_bound p zero_le_one (a n) (s n) (η/n)) (by norm_num)),?_,?_⟩
  · intro x
    simpa only [mul_comm] using b x
  · exact (short_square_gap _ _).le.trans e.le

theorem finite44_bulk {L B : ℝ} (hl : 0≤L) (hb : 0≤B)
    (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤L*m n)
    (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1) (f : C(PacketPoint,ℂ)) (hf : MirrorOddSymbol f) :
    ∃ K : ℝ,∀ η : ℝ,Finite44 (fun n => Matrix.of
      (bulkHessian (W n) (packetHessian (wrappedWindow g n) f) B (η/n))) K := by
  obtain ⟨K,k,b,h⟩ := smooth_bulk_tail p hl hb ε m a scale aspect g hg f hf
  refine ⟨K,fun η => ⟨k,fun d hd => ?_⟩⟩
  obtain ⟨_,qbound,_,u⟩ := h η
  obtain ⟨j,r⟩ := (u d hd).exists
  let P := bulkFejer ν B η f j
  have v : HasBlocks (m:=m) (fun _ => slabQuantize P) (fun x => slabSymbol P x) := by
    apply polynomial_blocks
    intro i
    unfold P bulkFejer fejerPolynomial
    exact fejer_mode_position _ _ _ _
  refine ⟨_,_,v,?_⟩
  filter_upwards [b,qbound j,r] with n l o e
  obtain ⟨_,l⟩ := l
  obtain ⟨_,e⟩ := e
  exact ⟨k,frame44_op (l η),frame44_op o,(short_square_gap _ _).le.trans e.le⟩

end
end SlabHeat3D.EulerSum
