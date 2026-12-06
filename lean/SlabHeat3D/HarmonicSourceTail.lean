import SlabHeat3D.SourceTimeIntegral
import SlabHeat3D.SourceSpacePair
import SlabHeat3D.SourceCumulativeTail
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open scoped SchwartzMap FourierTransform Matrix
variable {n M : ℕ} [NeZero M]
local notation "N" => Fin (n+1)
local notation "J" => SlabCoord (Site n M)
open scoped ContDiff
local notation "unitSpring" => (by norm_num : (0:ℝ)≤1)

/-- R13 §2, displayed harmonic source limit following (113), used
in (116). The left side is the R8 bracket in the true Gibbs law.
The right side is the bilinear dX dk integral of the backward step.
No Fourier weight or microscopic pairing identity is assumed. -/
theorem harmonic_source_tail {ν ℓ L B : ℝ} (hν : 0<ν) (hl : 0<ℓ) (hL : 0≤L)
    (ε : ℕ → ℝ) (m : ℕ → ℕ) [∀ n,NeZero (m n)] (he : ∀ n,0≤ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤L*m n)
    (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1) {f : PacketPoint → ℂ} (c : Continuous f)
    {ψ : ℝ → ℂ} (cp : ContDiff ℝ ∞ ψ) (sp : tsupport ψ ⊆ Ioo 0 (ℓ*B)) :
    IntegrableOn (fun r => ψ r*zeroCollisionPair ν ℓ r f) (Ioc 0 (ℓ*B)) ∧
    ∀ δ : ℝ,0<δ → ∀ᶠ n in atTop,∃ hs : 3*ε n<ν^4,
      let V := hartreeEnergyRoot n (m n) hν unitSpring (he n) hs
      let Q := packetTest V (wrappedWindow g n) f
      let R := fun t => sourceTimeTest ℓ B ψ (t/n)*harmonicSourcePair ν (ε n) V Q t
      IntegrableOn R (Ioi 0) ∧
      dist (∫ t in Ioi 0,R t) (∫ r in Ioc 0 (ℓ*B),ψ r*zeroCollisionPair ν ℓ r f)<δ := by
  have ip : IntegrableOn ψ (Ioc 0 (ℓ*B)) := cp.continuous.integrableOn_Ioc
  obtain ⟨β,w⟩ := source_weight_exists hl cp sp
  refine ⟨zero_collision_pair_integrable hν c ip,?_⟩
  intro δ hd
  have a := source_cumulative_tail hν hl hL ε m he scale aspect g hg c β.integrable ip
    (fun z hz => (w z hz).2) δ hd
  simp_rw [zero_collision_pair_frame hν ℓ _ c] at a
  filter_upwards [a] with n hn
  obtain ⟨hs,h⟩ := hn
  obtain ⟨i,e⟩ := harmonic_source_time_integral hν (he n) hs
    (packetHessian (M:=m n) (wrappedWindow g n) f) β (fun z hz => (w z hz).1)
  exact ⟨hs,i,by rw [←e] at h; exact h⟩

end
end SlabHeat3D
