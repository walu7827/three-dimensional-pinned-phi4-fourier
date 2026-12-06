import SlabHeat3D.WeightedReturn
import SlabHeat3D.FrequencyPhysicalProjection
import SlabHeat3D.FaceSecondReturn
import SlabHeat3D.PacketSecondReturn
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
local notation "H" => Lp ℂ 2 (cellLaw.prod waveLaw)
local notation "U" => (fun n (s : 3*ε n<ν^4) => hartreeEnergyRoot n (m n) p zero_le_one (he n) s)
local notation "C₀" => (fun n (s : 3*ε n<ν^4) => hartreeProfile n (m n) p zero_le_one (he n) s)

open scoped ContDiff
variable (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (hl : 0<ℓ) {R : ℝ} (hr : 0≤R) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤R*m n)
include scale hl hr aspect

/-- R13 before (117). The original middle gap now contains only the
fourth and sixth return and the negative collision read. -/
theorem face_weighted_return {α δ : ℝ} (ha : 0<α) (hd : 0<δ) (hb : δ≤B)
    (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1) :
    ∃ z : ℝ → H,Continuous z ∧ (∃ K : ℝ,0≤K ∧ ∀ η,‖z η‖≤K) ∧
      (∀ η,BarePositionAction ν p (fun x => faceImpactSymbol ν ℓ η ℓ x true) (z η)) ∧
      ∀ r : ℝ,0<r → ∀ᶠ n in atTop,∃ s : 3*ε n<ν^4,
        WeightedReturn (U n s) (C₀ n s) ν (ε n) B
          (fun η => faceHessian (U n s) (η/n)) (faceAngularDensity n (α*ε n^2) δ B)
          (wrappedWindow g n) z ((ε n:ℂ)^2*((n:ℂ)+1))
          (middleReading (α*ε n^2) (δ*n) (B*n) (faceCorrelationGap (U n s) ν (ε n))) r := by
  obtain ⟨z,c,k,a,h⟩ := face_frequency_projection p he scale hl hr aspect ha hd hb g hg
  refine ⟨z,c,k,a,fun r rp => ?_⟩
  have kp : 0<2*(ℓ+1) := by positivity
  filter_upwards [eventually_gt_atTop 0,return_prefactors scale,
    h _ (div_pos (half_pos rp) kp),
    face_second_return_tail p hl ha hd hb ε m he scale _ (half_pos rp)] with n hn b q d
  obtain ⟨s,q⟩ := q
  obtain ⟨_,d⟩ := d
  refine ⟨s,?_⟩
  exact weighted_return p (he n) s hn (hd.le.trans hb) (fun η => face_hessian_symmetric _ _)
    (fun η => face_hessian_mirror p (he n) s _) kp b.1 q d

/-- R13 before (116), with the Fourier density of the same time test.
The kernel calculation against the response is still to be made. -/
theorem packet_weighted_return (hb : 0≤B) (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
    (f : C(PacketPoint,ℂ)) (hf : MirrorOddSymbol f)
    {ψ : ℝ → ℂ} (cp : ContDiff ℝ ∞ ψ) (sp : tsupport ψ ⊆ Ioo 0 (ℓ*B)) :
    ∃ z : ℝ → H,Continuous z ∧ (∃ K : ℝ,0≤K ∧ ∀ η,‖z η‖≤K) ∧
      (∀ η,BarePositionAction ν p (reflectedBulkSymbol ν B η f) (z η)) ∧
      ∃ β : 𝓢(ℝ,ℂ),(∀ a,0≤a → (∫ η,β η*portPhase η a)=sourceTimeTest ℓ B ψ a) ∧
      ∀ r : ℝ,0<r → ∀ᶠ n in atTop,∃ s : 3*ε n<ν^4,
        let u := wrappedWindow g n
        WeightedReturn (U n s) (C₀ n s) ν (ε n) B
          (fun η => bulkHessian (U n s) (packetHessian u f) B (η/n)) β u z ((ε n:ℂ)^2*n)
          (∫ t in Ioc 0 (ℓ*B),ψ t*(responseAtTest ν (ε n) ℓ (packetTest (U n s) u f) t-
            zeroCollisionPair ν ℓ t f)) r := by
  obtain ⟨z,c,k,a,h⟩ := packet_frequency_projection p he scale hl hr aspect hb g hg f hf
  obtain ⟨β,v,t⟩ := packet_second_return_tail p hl hr hb ε m he scale aspect g hg f.continuous cp sp
  refine ⟨z,c,k,a,β,v,fun r rp => ?_⟩
  have kp : 0<2*(ℓ+1) := by positivity
  filter_upwards [eventually_gt_atTop 0,return_prefactors scale,
    h β _ (div_pos (half_pos rp) kp),t _ (half_pos rp)] with n hn b q d
  obtain ⟨s,q⟩ := q
  obtain ⟨_,i,d⟩ := d
  rw [dist_comm] at d
  refine ⟨s,?_⟩
  exact weighted_return p (he n) s hn hb
    (fun η => bulk_hessian_symmetric (packet_odd_symmetric _) _ _ _)
    (fun η => polar_bulk_mirror p (he n) s _ _ _ _) kp b.2 q ⟨i,d⟩

end
end SlabHeat3D
