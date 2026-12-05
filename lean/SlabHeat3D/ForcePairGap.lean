import SlabHeat3D.ForceEndpointMoments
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

/-- R10 (84) in energy rows. Only the initial law changes. -/
def forceGap (A : Root) (ν ε : ℝ) (p q : J → ℝ) :=
  (∫ x,chartRead A p x*chartRead A q x ∂gibbs n M ν 1 ε)-p ⬝ᵥ q

theorem force_independent_pair {m : Measure Ph} [IsProbabilityMeasure m]
    {f g : Ph → ℝ} {a b : BathSample M → ℝ}
    (hf : AllPowers m f) (hg : AllPowers m g)
    (ha : AllPowers (bathLaw M) a) (hb : AllPowers (bathLaw M) b)
    (za : (∫ w,a w ∂bathLaw M)=0) (zb : (∫ w,b w ∂bathLaw M)=0) :
    (∫ z : Ω,(f z.1+a z.2)*(g z.1+b z.2) ∂m.prod (bathLaw M))=
      (∫ x,f x*g x ∂m)+(∫ w,a w*b w ∂bathLaw M) := by
  have l : AllPowers (m.prod (bathLaw M)) (fun z => f z.1) :=
    fun r hr => (hf r hr).comp_measurePreserving measurePreserving_fst
  have k : AllPowers (m.prod (bathLaw M)) (fun z => g z.1) :=
    fun r hr => (hg r hr).comp_measurePreserving measurePreserving_fst
  have u : AllPowers (m.prod (bathLaw M)) (fun z => a z.2) :=
    fun r hr => (ha r hr).comp_measurePreserving measurePreserving_snd
  have v : AllPowers (m.prod (bathLaw M)) (fun z => b z.2) :=
    fun r hr => (hb r hr).comp_measurePreserving measurePreserving_snd
  have d := (l.mul v).integrable
  have e' := (k.mul u).integrable
  have h (x y s t : ℝ) : (x+s)*(y+t)=(x*y+x*t)+(y*s+s*t) := by ring
  simp_rw [h]
  have l' : Integrable (fun z : Ω => f z.1*g z.1+f z.1*b z.2) (m.prod (bathLaw M)) :=
    (l.mul k).integrable.add d
  have r' : Integrable (fun z : Ω => g z.1*a z.2+a z.2*b z.2) (m.prod (bathLaw M)) :=
    e'.add (u.mul v).integrable
  rw [integral_add l' r',
    integral_add (l.mul k).integrable d,integral_add e' (u.mul v).integrable,
    integral_prod_mul,integral_prod_mul,za,zb,mul_zero,mul_zero,add_zero,zero_add]
  exact congrArg₂ (·+·) (sample_integral measurePreserving_fst (hf.mul hg).integrable).2
    (sample_integral measurePreserving_snd (ha.mul hb).integrable).2

/-- Cancel the common bath covariance by stationarity under the
reference law. The law with interacting initial data need not be stationary. -/
theorem force_pair_gap {t : ℝ} (ht : 0≤t) (p q : J → ℝ) :
    (∫ z,chartRead W p (E t z)*chartRead W q (E t z) ∂μ)=
      p ⬝ᵥ q+forceGap W ν ε (S t p) (S t q) := by
  letI := gibbs_probability (n:=n) (M:=M) hν unitSpring he
  letI := harmonic_probability (n:=n) (M:=M) hν unitSpring he hs
  have g (f : Ph → ℝ) (h : TG f) := (physical_temperate_integrable hν unitSpring he h).1
  have r (f : Ph → ℝ) (h : TG f) := harmonic_integrable hν unitSpring he hs h
  obtain ⟨a,za⟩ := force_noise_moments W ht p
  obtain ⟨b,zb⟩ := force_noise_moments W ht q
  have x := (chartRead W (S t p)).hasTemperateGrowth
  have y := (chartRead W (S t q)).hasTemperateGrowth
  have h := (sample_integral (record_endpoint_law hν he hs ht)
    (r _ ((chartRead W p).hasTemperateGrowth.mul (chartRead W q).hasTemperateGrowth))).2
  change (∫ z,chartRead W p (E t z)*chartRead W q (E t z) ∂(Measure.prod ρ (bathLaw M)))=
    ∫ z,chartRead W p z*chartRead W q z ∂ρ at h
  simp_rw [force_endpoint_split hν he hs] at h ⊢
  rw [force_independent_pair (force_initial_powers r x) (force_initial_powers r y) a b za zb,
    chart_read_pair hν he hs,chart_read_pair hν he hs] at h
  rw [force_independent_pair (force_initial_powers g x) (force_initial_powers g y) a b za zb,forceGap]
  linarith

end
end SlabHeat3D
