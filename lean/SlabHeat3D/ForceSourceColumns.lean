import SlabHeat3D.ForceSignedRead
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

theorem force_sample_columns {A : Quad} (sym : ∀ a b,A a b=A b a)
    {t : ℝ} (ht : 0≤t) :
    let f := forceSample W t (hartreePerturbation C (energyAppellTensor W ρ (halfSlots A)))
    Integrable f μ ∧ (∫ z,f z ∂μ)=
      -3*∑ o : BathPort M,faceSign o*∑ i : I,∑ b : J,A (.inr i) b*
        (forceColumn W ν ε t (qrow i) (e b) (heatSite o):ℂ) := by
  intro f
  let r := fun (i : I) (b : J) => forceSample W t (fun x => (recordWick W (qrow i) (e b) x:ℂ))
  let g := fun i b z => A (.inr i) b*r i b z
  have k (i b) : Integrable (g i b) μ :=
    (force_signed_read hν he hs ht (qrow i) (e b)).1.const_mul _
  have l (i) := integrable_finset_sum univ fun b _ => k i b
  have h : f=fun z => -(∑ i,∑ b,g i b z) := by
    funext z
    unfold f forceSample
    rw [force_site_expansion hν he hs sym,neg_mul]
    simp only [g,r,forceSample,sum_mul,mul_assoc]
  rw [h]
  refine ⟨(integrable_finset_sum _ fun i _ => l i).neg,?_⟩
  rw [integral_neg,integral_finset_sum _ (fun i _ => l i)]
  have u (i) : (∫ z,∑ b,g i b z ∂μ)=∑ b,A (.inr i) b*
      (3*∑ o : BathPort M,faceSign o*(forceColumn W ν ε t (qrow i) (e b) (heatSite o):ℂ)) := by
    rw [integral_finset_sum _ (fun b _ => k i b)]
    refine sum_congr rfl fun b _ => ?_
    unfold g r
    rw [integral_const_mul,(force_signed_read hν he hs ht (qrow i) (e b)).2]
  simp_rw [u]
  rw [neg_mul]
  congr 1
  simp only [mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun o _ => sum_congr rfl fun b _ => by ring

theorem force_source_columns {A : Quad} (sym : ∀ a b,A a b=A b a)
    {t : ℝ} (ht : 0≤t) :
    harmonicSourcePair ν ε W (hartreePerturbation C (energyAppellTensor W ρ (halfSlots A))) t=
      (-3/(V:ℂ))*∑ o : BathPort M,faceSign o*∑ i : I,∑ b : J,A (.inr i) b*
        (forceColumn W ν ε t (qrow i) (e b) (heatSite o):ℂ) := by
  obtain ⟨i,h⟩ := force_sample_columns hν he hs sym ht
  rw [(force_sample_pair hν he hs t _ i).2,h,Complex.real_smul]
  push_cast
  ring

end
end SlabHeat3D
