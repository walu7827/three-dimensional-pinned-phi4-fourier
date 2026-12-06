import SlabHeat3D.SourceFrequencyIntegral
import SlabHeat3D.SourceCumulative
import SlabHeat3D.ClockFixedWindow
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
local notation "unitSpring" => (by norm_num : (0:ℝ)≤1)

/-- Frequency side of the harmonic source after R13 (113), on the
original sequence. The Fourier identity for the chosen test and
the microscopic move of slots must be supplied separately. -/
theorem source_cumulative_tail {ν ℓ L B : ℝ} (hν : 0<ν) (hl : 0<ℓ) (hL : 0≤L)
    (ε : ℕ → ℝ) (m : ℕ → ℕ) [∀ n,NeZero (m n)] (he : ∀ n,0≤ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤L*m n)
    (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1) {f : PacketPoint → ℂ} (c : Continuous f)
    {β ψ : ℝ → ℂ} (ib : Integrable β) (ip : IntegrableOn ψ (Ioc 0 (ℓ*B)))
    (fourierWeight : ∀ a : ℝ,0≤a → (∫ η,β η*portPhase η a)=
      ∫ r in Ioc 0 (ℓ*B),ψ r*hitBy (ℓ*a) r)
    (δ : ℝ) (hd : 0<δ) :
    ∀ᶠ n in atTop,∃ hs : 3*ε n<ν^4,
      dist (∫ η,β η*reversedQuadraticTrace
        (faceHessian (hartreeEnergyRoot n (m n) hν unitSpring (he n) hs) (η/n))
        (packetHessian (wrappedWindow g n) f))
        (∫ r in Ioc 0 (ℓ*B),ψ r*(∫ q,f (framePoint q)*
          zeroCollisionStep ν ℓ (ℓ*(framePoint q).1) r (framePoint q).2 ∂frameLaw))<δ := by
  have hm := clock_transverse_growth hL m aspect
  have small : ∀ᶠ n in atTop,3*ε n<ν^4 := by
    have t := (flight_coupling_limits he scale).1.const_mul (3:ℝ)
    rw [mul_zero] at t
    exact t.eventually_lt_const (by positivity)
  -- Fill only the unused finite prefix in the auxiliary limit.
  let e := fun n => if 3*ε n<ν^4 then ε n else 0
  have p (n) : 0≤e n := by unfold e; split; exact he n; exact le_rfl
  have s (n) : 3*e n<ν^4 := by
    unfold e
    split
    · assumption
    · rw [mul_zero]; positivity
  have t : Tendsto (fun n : ℕ => (n:ℝ)*e n^2) atTop (𝓝 ℓ) :=
    scale.congr' (small.mono fun n h => by simp [e,h])
  have same (n : ℕ) (a d : ℝ) (h : a=d) (pa : 0≤a) (pd : 0≤d)
      (sa : 3*a<ν^4) (sd : 3*d<ν^4) :
      hartreeEnergyRoot n (m n) hν unitSpring pa sa=
      hartreeEnergyRoot n (m n) hν unitSpring pd sd := by subst d; rfl
  have v := source_frequency_integral hν p s t hl hm g hg c ib
  rw [backward_source_cumulative hν hl c ib ip fourierWeight] at v
  filter_upwards [small,Metric.tendsto_nhds.mp v δ hd] with n hn h
  refine ⟨hn,?_⟩
  rw [same n (ε n) (e n) (by simp [e,hn]) (he n) (p n) hn (s n)]
  exact h

end
end SlabHeat3D
