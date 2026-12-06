import SlabHeat3D.ForcePairGap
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

/-- After removing two momentum legs, the two possibilities leave
a mixed pair or a position pair. Only the mixed pair has a harmonic mean. -/
theorem force_second_read {t : ℝ} (ht : 0≤t) (p q : J → ℝ) (a b : ℝ) :
    let f := fun z => wickSecond (p ⬝ᵥ p) a b (chartRead W p (E t z)) (chartRead W q (E t z))
    Integrable f μ ∧ (∫ z,f z ∂μ)=
      6*a^2*(p ⬝ᵥ q+forceGap W ν ε (S t p) (S t q))+
      6*a*b*forceGap W ν ε (S t p) (S t p) := by
  letI := gibbs_probability (n:=n) (M:=M) hν unitSpring he
  have i := force_endpoint_product hν he hs ht p q
  have j := force_endpoint_product hν he hs ht p p
  have c : Integrable (fun _ : Ω => p ⬝ᵥ p) μ := integrable_const _
  have k : Integrable (fun z => chartRead W p (E t z)*chartRead W p (E t z)-p ⬝ᵥ p) μ :=
    j.sub c
  simp only [wickSecond,pow_two]
  refine ⟨(i.const_mul _).add (k.const_mul _),?_⟩
  rw [integral_add (i.const_mul _) (k.const_mul _),integral_const_mul,integral_const_mul,
    integral_sub j c,integral_const,probReal_univ,one_smul,
    force_pair_gap hν he hs ht,force_pair_gap hν he hs ht]
  ring

theorem force_two_leg_read {t : ℝ} (ht : 0≤t) (p q : J → ℝ) (j : I) :
    let a := S t p (.inr j)
    let b := S t q (.inr j)
    (∫ z : Ω,(z.1.2 j^2-1)*recordWick W p q (E t z) ∂μ)=
      6*a^2*(p ⬝ᵥ q+forceGap W ν ε (S t p) (S t q))+
      6*a*b*forceGap W ν ε (S t p) (S t p) := by
  intro a b
  letI := gibbs_probability (n:=n) (M:=M) hν unitSpring he
  obtain ⟨i,h⟩ := force_second_read hν he hs ht p q a b
  rw [←h,integral_prod_symm _ (force_record_integrable hν he hs ht p q j),
    integral_prod_symm _ i]
  exact integral_congr_ae (ae_of_all _ fun w => force_noise_slice hν he hs p q j t w)

end
end SlabHeat3D
