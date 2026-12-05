import SlabHeat3D.PhysicalWeightedReturn
import SlabHeat3D.ResponseReturn
import SlabHeat3D.ResponsePacketKernel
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

theorem face_response_return {α δ : ℝ} (ha : 0<α) (hd : 0<δ) (hb : δ≤B)
    (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1) :
    ∃ z : ℝ → H,Continuous z ∧ (∃ K : ℝ,0≤K ∧ ∀ η,‖z η‖≤K) ∧
      (∀ η,BarePositionAction ν p (fun x => faceImpactSymbol ν ℓ η ℓ x true) (z η)) ∧
      ∀ r : ℝ,0<r → ∀ᶠ n in atTop,∃ s : 3*ε n<ν^4,
        ∃ hn : 0<n,∃ hu : cMass (wrappedWindow g n)=1,
        let h := responseVector (M:=m n) p (he n) s hn hl hu
        let v := responseVelocity (M:=m n) (ℓ:=ℓ) p (he n) s (wrappedWindow g n)
        ResponseReturn (U n s) (C₀ n s) ν (ε n) ℓ B
          (fun η => faceHessian (U n s) (η/n)) (faceAngularDensity n (α*ε n^2) δ B)
          (wrappedWindow g n) z h v ((ε n:ℂ)^2*((n:ℂ)+1))
          (middleReading (α*ε n^2) (δ*n) (B*n) (faceCorrelationGap (U n s) ν (ε n))) r := by
  obtain ⟨z,c,k,a,q⟩ := face_weighted_return p he scale hl hr aspect ha hd hb g hg
  refine ⟨z,c,k,a,fun r rp => ?_⟩
  filter_upwards [q r rp,eventually_gt_atTop 0,wrapped_unit g hg] with n d hn hu
  obtain ⟨s,d⟩ := d
  exact ⟨s,hn,hu,response_return p (he n) s hn hl (hd.le.trans hb) hu d⟩

theorem packet_response_return (hb : 0≤B) (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
    (f : C(PacketPoint,ℂ)) (hf : MirrorOddSymbol f)
    {ψ : ℝ → ℂ} (cp : ContDiff ℝ ∞ ψ) (sp : tsupport ψ ⊆ Ioo 0 (ℓ*B)) :
    ∃ z : ℝ → H,Continuous z ∧ (∃ K : ℝ,0≤K ∧ ∀ η,‖z η‖≤K) ∧
      (∀ η,BarePositionAction ν p (reflectedBulkSymbol ν B η f) (z η)) ∧
      ∃ β : 𝓢(ℝ,ℂ),(∀ a,0≤a → (∫ η,β η*portPhase η a)=sourceTimeTest ℓ B ψ a) ∧
      ∀ r : ℝ,0<r → ∀ᶠ n in atTop,∃ s : 3*ε n<ν^4,
        ∃ hn : 0<n,∃ hu : cMass (wrappedWindow g n)=1,
        let h := responseVector (M:=m n) p (he n) s hn hl hu
        let v := responseVelocity (M:=m n) (ℓ:=ℓ) p (he n) s (wrappedWindow g n)
        let u := wrappedWindow g n
        ResponseReturn (U n s) (C₀ n s) ν (ε n) ℓ B
          (fun η => bulkHessian (U n s) (packetHessian u f) B (η/n)) β u z h v ((ε n:ℂ)^2*n)
          (∫ t in Ioc 0 (ℓ*B),ψ t*((∫ x,f x*h t x ∂cellLaw.prod waveLaw)-
            zeroCollisionPair ν ℓ t f)) r := by
  obtain ⟨z,c,k,a,β,i,q⟩ := packet_weighted_return p he scale hl hr aspect hb g hg f hf cp sp
  refine ⟨z,c,k,a,β,i,fun r rp => ?_⟩
  filter_upwards [q r rp,eventually_gt_atTop 0,wrapped_unit g hg] with n d hn hu
  obtain ⟨s,d⟩ := d
  refine ⟨s,hn,hu,?_⟩
  have eq : (∫ t in Ioc 0 (ℓ*B),ψ t*(responseAtTest ν (ε n) ℓ
      (packetTest (U n s) (wrappedWindow g n) f) t-zeroCollisionPair ν ℓ t f))=
      ∫ t in Ioc 0 (ℓ*B),ψ t*((∫ x,f x*responseVector (M:=m n) p (he n) s hn hl hu t x
        ∂cellLaw.prod waveLaw)-zeroCollisionPair ν ℓ t f) := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [response_packet_pair p (he n) s hn hl hu f hf ht.1.le]
  dsimp only at d eq
  rw [eq] at d
  exact response_return p (he n) s hn hl hb hu d

end
end SlabHeat3D
