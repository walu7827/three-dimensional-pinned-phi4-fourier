import SlabHeat3D.ParityResponse
import SlabHeat3D.SmoothParity
namespace SlabHeat3D
open MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal Matrix SchwartzMap InnerProductSpace ComplexConjugate Interval ContDiff
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1200000
local notation "μ" => cellLaw.prod waveLaw
local notation "H" => Lp ℂ 2 (cellLaw.prod waveLaw)
local notation "K" => Lp ℂ 2 waveLaw
variable {ν ℓ : ℝ}

variable {B : ℝ}
variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
variable {ε : ℕ → ℝ} (p : 0<ν) (he : ∀ n,0≤ε n)
local notation "U" => (fun n (s : 3*ε n<ν^4) => hartreeEnergyRoot n (m n) p zero_le_one (he n) s)
local notation "C₀" => (fun n (s : 3*ε n<ν^4) => hartreeProfile n (m n) p zero_le_one (he n) s)

/-- R13 (116) in the original symmetry space. The almost everywhere
identity spells out which response enters the Volterra integral. -/
theorem packet_parity_return
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (hl : 0<ℓ) {R : ℝ} (hr : 0≤R) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤R*m n)
    (hb : 0≤B) (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
    (f : C(PacketPoint,ℂ)) (hf : SlabTestParity f)
    {ψ : ℝ → ℂ} (cp : ContDiff ℝ ∞ ψ) (sp : tsupport ψ ⊆ Ioo 0 (ℓ*B)) :
    ∃ β : 𝓢(ℝ,ℂ),(∀ a,0≤a → (∫ η,β η*portPhase η a)=sourceTimeTest ℓ B ψ a) ∧
      ∀ r : ℝ,0<r → ∀ᶠ n in atTop,∃ s : 3*ε n<ν^4,
        ∃ hn : 0<n,∃ hu : cMass (wrappedWindow g n)=1,
        let u := wrappedWindow g n
        let h := responseVector (M:=m n) p (he n) s hn hl hu
        let v := responseVelocity (M:=m n) (ℓ:=ℓ) p (he n) s u
        let A := fun η : ℝ => bulkHessian (U n s) (packetHessian u f) B (η/n)
        let high := fun η => β η*sourceRead ν 1 (ε n) (B*n) (η/n)
          (highReturn (U n s) (C₀ n s) (A η) (B*n) (η/n))
        let c := response_vector_cont (M:=m n) p (he n) s hn hl hu
        let φ := parityProduct (ℓ*B) cp.continuous f
        let y := parityWeakVector p ℓ B c
        IsSlabResponse (U n s) ν (ε n) ℓ u h v ∧
        (∀ η,ReturnProjection (U n s) (C₀ n s) (A η) (B*n) (η/n)) ∧ Integrable high ∧
        ((fun t => (y t : H)) =ᵐ[volume.restrict (Ioc 0 (ℓ*B))] fun t =>
          slabParity.starProjection (h t)+slabVolterra p ℓ (slabParity.starProjection ∘ h) t-
            zeroCollisionVector ν ℓ t) ∧
        dist (parityTimePair φ y) ((ε n:ℂ)^2*n*(∫ η,high η))<r := by
  obtain ⟨β,inv,t⟩ := packet_weak_return p he scale hl hr aspect hb g hg f (slab_test_mirror hf) cp sp
  refine ⟨β,inv,fun r rp => ?_⟩
  filter_upwards [t r rp] with n q
  obtain ⟨s,hn,hu,h,proj,i,err⟩ := q
  refine ⟨s,hn,hu,h,proj,i,parity_weak_ae p hl B _,?_⟩
  dsimp only
  rw [parity_weak_pair p ℓ B _ cp.continuous hf]
  exact err

end
end SlabHeat3D
