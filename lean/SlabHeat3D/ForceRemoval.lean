import SlabHeat3D.ForceIntegralEstimate
import SlabHeat3D.ForceFrequencyRead
import SlabHeat3D.ForceDensityLimits
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open scoped Interval ContDiff FourierTransform
open scoped Matrix
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "I" => Site n M
local notation "Ph" => Phase n M
local notation "Quad" => J → J → ℂ
local notation "TG" => Function.HasTemperateGrowth
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4) (hn : 0<n)
local notation "unitSpring" => (zero_le_one : (0:ℝ)≤1)
local notation "W" => hartreeEnergyRoot n M hν unitSpring he hs
local notation "ρ" => referenceGibbs W
local notation "G" => gibbs n M ν 1 ε
local notation "C" => hartreeProfile n M hν unitSpring he hs
local notation "H" => harmonicTransition W
local notation "Root" => Matrix I I ℝ
local notation "qrow" => (fun i : I => energyTestRow W (siteTestRow i))
local notation "prow" => (fun i : I => (Pi.single (Sum.inr i) 1 : J → ℝ))
open ProbabilityTheory
local notation "Ω" => PreparedSample n M
local notation "μ" => Measure.prod G (bathLaw M)
local notation "D" => decodeEnergy W⁻¹
local notation "S" => oneCoefficientFlow W
local notation "E" => recordEndpoint W
local notation "V" => slabVolume n M
local notation "e" => (fun a : J => (Pi.single a 1 : J → ℝ))

/-- Split (112) only after verifying integrability. The unscaled
second return remains integrable whenever ε is nonzero. -/
theorem force_remove {b a d : ℝ → ℂ} {w : ℝ → ℝ} {r ε K : ℝ}
    (hr : 0≤r) (hp : 0<ε) (iw : Integrable w)
    (i : Integrable (fun η => b η*((ε:ℂ)*a η+(ε:ℂ)^2*d η)))
    (j : Integrable (fun η => b η*a η))
    (h : ∀ η,‖b η*a η‖≤K*w η) :
    Integrable (fun η => b η*d η) ∧
    dist ((r:ℂ)*(∫ η,b η*((ε:ℂ)*a η+(ε:ℂ)^2*d η)))
      ((ε:ℂ)^2*r*(∫ η,b η*d η))≤K*(r*ε*(∫ η,w η)) := by
  have p : (ε:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hp.ne'
  have k : Integrable (fun η => b η*d η) := by
    refine ((i.sub (j.const_mul (ε:ℂ))).div_const ((ε:ℂ)^2)).congr ?_
    filter_upwards with η
    simp only [Pi.sub_apply]
    field_simp
    ring
  have l := (norm_integral_le_integral_norm (fun η => b η*a η)).trans
    (integral_mono j.norm (iw.const_mul K) h)
  rw [integral_const_mul] at l
  refine ⟨k,?_⟩
  have e' (η) : b η*((ε:ℂ)*a η+(ε:ℂ)^2*d η)=
      (ε:ℂ)*(b η*a η)+(ε:ℂ)^2*(b η*d η) := by ring
  simp_rw [e']
  rw [integral_add (j.const_mul _) (k.const_mul _),integral_const_mul,integral_const_mul,dist_eq_norm,
    show (r:ℂ)*((ε:ℂ)*(∫ η,b η*a η)+(ε:ℂ)^2*(∫ η,b η*d η))-
      (ε:ℂ)^2*r*(∫ η,b η*d η)=(r:ℂ)*ε*(∫ η,b η*a η) by ring,
    norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg hr,abs_of_pos hp]
  exact (mul_le_mul_of_nonneg_left l (mul_nonneg hr hp.le)).trans_eq (by ring)

theorem force_frequency_bound (U : Root) (c : Field n M) (ν ε : ℝ) {T : ℝ} (ht : 0≤T)
    (ξ : ℝ) (F : Ph → ℂ) :
    ‖forceFrequency U c ν ε T ξ F‖≤
      ∫ t in Ioc 0 T,‖harmonicSourcePair ν ε U (hartreePerturbation c F) t‖ := by
  rw [forceFrequency,intervalIntegral.integral_of_le ht]
  exact force_phase_mass _ _ _

theorem force_positive_scale {ν ℓ : ℝ} (hν : 0<ν) (hl : 0<ℓ)
    (ε : ℕ → ℝ) (he : ∀ n,0≤ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ)) :
    ∀ᶠ n in atTop,0<ε n ∧ 3*ε n<ν^4 := by
  have l := (flight_coupling_limits he scale).1.const_mul 3
  rw [mul_zero] at l
  filter_upwards [scale.eventually_const_lt hl,l.eventually_lt_const (by positivity : 0<ν^4)] with n p q
  refine ⟨(he n).lt_of_ne (fun h => ?_),q⟩
  simp [←h] at p

end
end SlabHeat3D
