import SlabHeat3D.ForceSliceMoments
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

/-- Use the measurable affine endpoint under the actual preparation.
The unnormalised sample retains the signed source at the initial state. -/
def forceSample (A : Root) (t : ℝ) (f : Ph → ℂ) (z : Ω) :=
  f (recordEndpoint A t z)*(sigma (momentumReverse z.1).2:ℂ)

theorem force_sample_pair (t : ℝ) (f : Ph → ℂ) (i : Integrable (forceSample W t f) μ) :
    Integrable (fun x => H t f x*(sigma (momentumReverse x).2:ℂ)) G ∧
    harmonicSourcePair ν ε W f t=((1/V):ℝ) • (∫ z,forceSample W t f z ∂μ) := by
  letI := gibbs_probability (n:=n) (M:=M) hν unitSpring he
  have h (x : Ph) : H t f x*(sigma (momentumReverse x).2:ℂ)=
      ∫ w,forceSample W t f (x,w) ∂bathLaw M := by
    rw [harmonicTransition,←integral_mul_const]
    apply integral_congr_ae
    filter_upwards [record_endpoint_ae (n:=n) (M:=M) hν he hs] with w hw
    rw [forceSample,hw x t]
  simp_rw [harmonicSourcePair,h,integral_prod _ i]
  exact ⟨i.integral_prod_left,trivial⟩

theorem force_signed_source (x : Ph) :
    (sigma (momentumReverse x).2:ℂ)=
      (1/2:ℂ)*∑ o : BathPort M,faceSign o*((x.2 (heatSite o)^2-1:ℝ):ℂ) := by
  have h : sigma (momentumReverse x).2=sigma x.2 := by simp [sigma,momentumReverse]
  have p (o : BathPort M) : faceSign o=(bathParity o:ℂ) := by
    cases a : o.1 <;> simp [faceSign,bathParity,a]
  rw [h]
  simp_rw [p,←Complex.ofReal_mul,←Complex.ofReal_sum,parity_centered]
  push_cast
  ring

/-- Expand the actual perturbation of the symmetric input, including its minus sign. -/
theorem force_site_expansion {A : Quad} (sym : ∀ a b,A a b=A b a) (x : Ph) :
    hartreePerturbation C (energyAppellTensor W ρ (halfSlots A)) x=
      -(∑ i : I,∑ b : J,A (.inr i) b*(recordWick W (qrow i) (e b) x:ℂ)) := by
  rw [harmonic_two_tensor hν unitSpring he hs,hartreePerturbation,←sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [force_momentum_row W sym,mul_sum,←sum_neg_distrib]
  refine sum_congr rfl fun b _ => ?_
  rw [recordWick,site_record_variance hν he hs,site_read hν he hs,chart_read_value,
    single_dotProduct,one_mul,wickLeft]
  push_cast
  ring

end
end SlabHeat3D
