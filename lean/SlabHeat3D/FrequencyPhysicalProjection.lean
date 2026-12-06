import SlabHeat3D.FrequencyReturnLimit
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal Matrix SchwartzMap
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000

variable {ν ℓ B : ℝ}
variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
variable {ε : ℕ → ℝ} (p : 0<ν) (he : ∀ n,0≤ε n)
local notation "S" => (fun n => Site n (m n))
local notation "J" => (fun n => SlabCoord (S n))
local notation "H" => Lp ℂ 2 (cellLaw.prod waveLaw)
local notation "U" => (fun n (s : 3*ε n<ν^4) => hartreeEnergyRoot n (m n) p zero_le_one (he n) s)
local notation "C₀" => (fun n (s : 3*ε n<ν^4) => hartreeProfile n (m n) p zero_le_one (he n) s)

variable (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (hl : 0<ℓ) {R : ℝ} (hr : 0≤R) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤R*m n)
include scale hl hr aspect

/-- R13 (115) for the original face input and moving density (88). -/
theorem face_frequency_projection {α δ : ℝ} (ha : 0<α) (hd : 0<δ) (hB : δ≤B)
    (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1) :
    ∃ z : ℝ → H,Continuous z ∧ (∃ K : ℝ,0≤K ∧ ∀ η,‖z η‖≤K) ∧
      (∀ η,BarePositionAction ν p (fun x => faceImpactSymbol ν ℓ η ℓ x true) (z η)) ∧
      ∀ r : ℝ,0<r → ∀ᶠ n in atTop,∃ s : 3*ε n<ν^4,
        FrequencyProjection (U n s) (C₀ n s) ν (ε n) B
          (fun η => faceHessian (U n s) (η/n)) (faceAngularDensity n (α*ε n^2) δ B)
          (wrappedWindow g n) z r := by
  have hb := hd.le.trans hB
  choose z a t using fun η => face_true_fourth_limit p he scale hr aspect hl hb η g hg
  obtain ⟨c,K,k,b⟩ := face_collision_frequency p ℓ a
  obtain ⟨_,D,e,_,d,w⟩ := return_crossing_window p hb hr (by norm_num : (0:ℝ)≤1/2)
  refine ⟨z,c,⟨K,k,b⟩,a,frequency_return_limit p he hb g hg
    (fun n V η => faceHessian V (η/n)) (face_frequency_weight ha hd hB scale) c b t d ?_
    (face_fourth_reduction p hl ha hd hB ε m he scale)⟩
  filter_upwards [aspect,(flight_coupling_limits he scale).1.eventually_lt_const e] with n size small
  intro s
  refine ⟨?_,fun η => w n (m n) size (ε n) (he n) small.le s _
    (face_hessian_bound p zero_le_one (he n) s (η/n))⟩
  intro i j
  have eq : faceTimeHessian (U n s)=transportedHessian (U n s) faceInitial :=
    (funext (transport_face _)).symm
  simp_rw [←integrated_face,eq]
  exact return_matrix_measurable _ _ (transport_cont _ faceInitial) i j

/-- R13 (115) for the reflected packet. The same joint collision
symbol works for every Schwartz weight, including βψ in (116). -/
theorem packet_frequency_projection (hb : 0≤B) (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
    (f : C(PacketPoint,ℂ)) (hf : MirrorOddSymbol f) :
    ∃ z : ℝ → H,Continuous z ∧ (∃ K : ℝ,0≤K ∧ ∀ η,‖z η‖≤K) ∧
      (∀ η,BarePositionAction ν p (reflectedBulkSymbol ν B η f) (z η)) ∧
      ∀ β : 𝓢(ℝ,ℂ),∀ r : ℝ,0<r → ∀ᶠ n in atTop,∃ s : 3*ε n<ν^4,
        FrequencyProjection (U n s) (C₀ n s) ν (ε n) B
          (fun η => bulkHessian (U n s) (packetHessian (wrappedWindow g n) f) B (η/n))
          β (wrappedWindow g n) z r := by
  choose z a t using fun η => packet_true_fourth_limit p he scale hr aspect hb η g hg f hf
  obtain ⟨c,K,k,b⟩ := packet_collision_frequency p hb f a
  obtain ⟨G,h⟩ := packet_symbol_bounded f.continuous
  obtain ⟨_,D,e,_,d,w⟩ := return_crossing_window p hb hr (mul_nonneg hb (abs_nonneg G))
  refine ⟨z,c,⟨K,k,b⟩,a,fun β => frequency_return_limit p he hb g hg
    (fun n V η => bulkHessian V (packetHessian (wrappedWindow g n) f) B (η/n))
    (packet_frequency_weight β) c b t d ?_
    (packet_fourth_reduction p hl hb ε m he scale g hg f.continuous β)⟩
  filter_upwards [aspect,(flight_coupling_limits he scale).1.eventually_lt_const e,
    wrapped_unit g hg,eventually_gt_atTop 0] with n size small unit hn
  intro s
  refine ⟨return_matrix_measurable _ _ (bulk_time_cont _ _),fun η => ?_⟩
  apply w n (m n) size (ε n) (he n) small.le s
  exact bulk_hessian_bound p zero_le_one (he n) hn s hb (abs_nonneg G)
    (packet_hessian_bound unit f.continuous (abs_nonneg G)
      (fun x hx => (h x hx).trans (le_abs_self G))) (η/n)

end
end SlabHeat3D
