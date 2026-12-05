import SlabHeat3D.FaceSourceFrequency
import SlabHeat3D.PacketSourceFrequency
import SlabHeat3D.WeakSourceLeft
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open scoped Interval ContDiff Matrix SchwartzMap

/-- The same density works before taking the size limit. R13 (112)
now supplies the time pairing on the left of (116), up to o(1), with
both full return terms still present. -/
theorem weak_source_frequency_tail {ν ℓ L B : ℝ} (hν : 0<ν) (hl : 0<ℓ) (hL : 0≤L)
    (hb : 0≤B) (ε : ℕ → ℝ) (m : ℕ → ℕ) [∀ n,NeZero (m n)] (he : ∀ n,0≤ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤L*m n)
    (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1) {f : PacketPoint → ℂ} (c : Continuous f)
    {ψ : ℝ → ℂ} (cp : ContDiff ℝ ∞ ψ) (sp : tsupport ψ ⊆ Ioo 0 (ℓ*B)) :
    ∃ β : 𝓢(ℝ,ℂ),(∀ a,0≤a → (∫ η,β η*portPhase η a)=sourceTimeTest ℓ B ψ a) ∧
      ∀ δ : ℝ,0<δ → ∀ᶠ n in atTop,∃ hs : 3*ε n<ν^4,
        let V := hartreeEnergyRoot n (m n) hν (zero_le_one : (0:ℝ)≤1) (he n) hs
        let C := hartreeProfile n (m n) hν (zero_le_one : (0:ℝ)≤1) (he n) hs
        let u := wrappedWindow g n
        let Q := packetTest V u f
        let F := fun η => energyAppellTensor V (referenceGibbs V)
          (halfSlots (bulkHessian V (packetHessian u f) B (η/n)))
        let r := fun η => β η*sourceFrequencyReturn V C ν (ε n) (B*n) (η/n) (F η)
        Integrable r ∧ dist ((n:ℂ)*∫ η,r η)
          (∫ t in Ioc 0 (ℓ*B),ψ t*(responseAtTest ν (ε n) ℓ Q t-zeroCollisionPair ν ℓ t f))<δ := by
  obtain ⟨β,e⟩ := source_weight_exists hl cp sp
  have b := fun a ha => (e a ha).1
  refine ⟨β,b,?_⟩
  intro δ hd
  filter_upwards [weak_source_left_tail hν hl hL ε m he scale aspect g hg c cp sp δ hd,
    eventually_gt_atTop 0] with n h hn
  obtain ⟨hs,q⟩ := h
  obtain ⟨i,r⟩ := packet_source_frequency (M:=m n) hν (he n) hs hn hl hb cp sp β b
    (wrappedWindow g n) f
  exact ⟨hs,i,by rw [←r]; exact q⟩

end
end SlabHeat3D
