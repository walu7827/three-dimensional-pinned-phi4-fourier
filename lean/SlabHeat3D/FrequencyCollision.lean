import SlabHeat3D.FrequencyRays
import SlabHeat3D.FrequencySlice
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal Matrix SchwartzMap
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000

variable {ν ℓ B : ℝ}
local notation "μ" => cellLaw.prod waveLaw
local notation "H" => Lp ℂ 2 (cellLaw.prod waveLaw)
local notation "Fn" => PacketPoint → ℂ

/-- The chosen output at each frequency is continuous as a joint L²
class. No joint pointwise representative of that output is required. -/
theorem frequency_collision (p : 0<ν) {f : ℝ → Fn} {z : ℝ → H}
    (a : ∀ η,BarePositionAction ν p (f η) (z η)) (m : ∀ η,MemLp (f η) 2 μ)
    (c : ∀ x ∈ bulkRegular,Continuous (fun η => f η x))
    {K : ℝ} (b : ∀ η x,x ∈ bulkRegular → ‖f η x‖≤K) :
    Continuous z ∧ ∃ R : ℝ,0≤R ∧ ∀ η,‖z η‖≤R := by
  let D := fun η ξ => ∫ x,‖f η x-f ξ x‖^2 ∂μ
  let A := ‖bareCollisionOperator ν p‖^2
  have meas (η ξ) : AEStronglyMeasurable (fun x => ‖f η x-f ξ x‖^2) μ :=
    ((m η).aestronglyMeasurable.sub (m ξ).aestronglyMeasurable).norm.pow 2
  have bound (η ξ) : ∀ᵐ x ∂μ,‖‖f η x-f ξ x‖^2‖≤(K+K)^2 := by
    filter_upwards [frequency_regular] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
      (add_le_add (b η x hx) (b ξ x hx))) 2
  have q (η ξ) : ‖z η-z ξ‖≤Real.sqrt (A*D η ξ) :=
    (Real.sqrt_sq (norm_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt
      (frequency_slice_difference p (m η) (m ξ) (a η) (a ξ)))
  constructor
  · refine continuous_iff_continuousAt.mpr fun ξ => tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    have h : Continuous (fun η => D η ξ) :=
      continuous_of_dominated (fun η => meas η ξ) (fun η => bound η ξ)
        (integrable_const _) (frequency_regular.mono fun x hx =>
          ((c x hx).sub continuous_const).norm.pow 2)
    have t := (h.continuousAt (x:=ξ)).tendsto.const_mul A
    have e : D ξ ξ=0 := by simp [D]
    rw [e,mul_zero] at t
    exact squeeze_zero (fun _ => norm_nonneg _) (fun η => q η ξ)
      (by simpa only [Real.sqrt_zero] using t.sqrt)
  · let R := Real.sqrt (A*(∫ _x : PacketPoint,(K+K)^2 ∂μ))
    refine ⟨R+‖z 0‖,add_nonneg (Real.sqrt_nonneg _) (norm_nonneg _),fun η => ?_⟩
    have v : D η 0≤∫ _x : PacketPoint,(K+K)^2 ∂μ :=
      integral_mono_ae ((integrable_const _).mono' (meas η 0) (bound η 0))
        (integrable_const _) ((bound η 0).mono fun _ h => (Real.le_norm_self _).trans h)
    have u : ‖z η-z 0‖≤R := (q η 0).trans (Real.sqrt_le_sqrt
      (mul_le_mul_of_nonneg_left v (sq_nonneg _)))
    exact (norm_le_norm_sub_add (z η) (z 0)).trans (add_le_add u le_rfl)

theorem face_collision_frequency (p : 0<ν) (ℓ : ℝ) {z : ℝ → H}
    (a : ∀ η,BarePositionAction ν p (fun x => faceImpactSymbol ν ℓ η ℓ x true) (z η)) :
    Continuous z ∧ ∃ R : ℝ,0≤R ∧ ∀ η,‖z η‖≤R := by
  obtain ⟨_,_,h,_⟩ := bare_physical_position p
  exact frequency_collision p a (fun η => (h ℓ η).choose)
    (fun _ hx => face_frequency_cont p ℓ hx) (fun η x _ => face_impact_bound p ℓ η ℓ x true)

theorem packet_collision_frequency (p : 0<ν) (hb : 0≤B) (f : C(PacketPoint,ℂ)) {z : ℝ → H}
    (a : ∀ η,BarePositionAction ν p (reflectedBulkSymbol ν B η f) (z η)) :
    Continuous z ∧ ∃ R : ℝ,0≤R ∧ ∀ η,‖z η‖≤R := by
  obtain ⟨_,_,_,h⟩ := bare_physical_position p
  obtain ⟨K,b⟩ := packet_symbol_bounded f.continuous
  exact frequency_collision p a (fun η => (h B hb η f).choose)
    (fun _ hx => packet_frequency_cont p B f hx)
    (fun η _ hx => bulk_branch_bound p η hb hx true b)

end
end SlabHeat3D
