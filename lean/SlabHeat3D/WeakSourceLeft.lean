import SlabHeat3D.HarmonicSourceTail
import SlabHeat3D.SourceResponseTest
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

/-- The left side of R13 (112) for the packet input is the time
test of h_n − h₀ up to o(1), as used in (116). This does not identify
the Duhamel terms on the right of (112). -/
theorem weak_source_left_tail {ν ℓ L B : ℝ} (hν : 0<ν) (hl : 0<ℓ) (hL : 0≤L)
    (ε : ℕ → ℝ) (m : ℕ → ℕ) [∀ n,NeZero (m n)] (he : ∀ n,0≤ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤L*m n)
    (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1) {f : PacketPoint → ℂ} (c : Continuous f)
    {ψ : ℝ → ℂ} (cp : ContDiff ℝ ∞ ψ) (sp : tsupport ψ ⊆ Ioo 0 (ℓ*B))
    (δ : ℝ) (hd : 0<δ) :
    ∀ᶠ n in atTop,∃ hs : 3*ε n<ν^4,
      let V := hartreeEnergyRoot n (m n) hν unitSpring (he n) hs
      let Q := packetTest V (wrappedWindow g n) f
      dist (∫ t in Ioi 0,sourceTimeTest ℓ B ψ (t/n)*
        (preparedSourcePair ν (ε n) Q t-harmonicSourcePair ν (ε n) V Q t))
        (∫ r in Ioc 0 (ℓ*B),ψ r*(responseAtTest ν (ε n) ℓ Q r-zeroCollisionPair ν ℓ r f))<δ := by
  obtain ⟨iz,h⟩ := harmonic_source_tail hν hl hL ε m he scale aspect g hg c cp sp
  filter_upwards [h δ hd,eventually_gt_atTop 0] with n a hn
  obtain ⟨hs,i,e⟩ := a
  refine ⟨hs,?_⟩
  intro V Q
  obtain ⟨j,k,p⟩ := prepared_source_time_test hν (he n) hn hl cp.continuous.integrableOn_Ioc sp
    (packet_test_growth V (wrappedWindow g n) f)
  simp only [mul_sub]
  rw [integral_sub j i,integral_sub k iz,p,dist_sub_left]
  exact e

end
end SlabHeat3D
