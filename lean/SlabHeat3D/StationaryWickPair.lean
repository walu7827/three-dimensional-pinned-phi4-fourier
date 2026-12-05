import SlabHeat3D.RecordWickMean
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
open Matrix
open scoped Matrix MatrixOrder
variable {n : ℕ}
local notation "N" => Fin (n+1)
variable {M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "I" => Site n M
local notation "oneSpring" => (by norm_num : (0:ℝ)≤1)
local notation "Mat" => Matrix J J ℂ
local notation "RM" => Matrix J J ℝ
local notation "Root" => Matrix I I ℝ
local notation "V" => slabVolume n M
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν oneSpring he hs
local notation "K" => physicalHartree n M hν oneSpring he hs
local notation "Ph" => Phase n M
local notation "ρ" => referenceGibbs U
local notation "vH" => hartreeProfile n M hν oneSpring he hs
open ProbabilityTheory
local notation "Ω" => PreparedSample n M
local notation "μ" => Measure.prod ρ (bathLaw M)
local notation "TG" => Function.HasTemperateGrowth
local notation "D" => decodeEnergy U⁻¹

theorem record_path_ae (t : ℝ) :
    (fun z : Ω => referencePath U z t)=ᵐ[μ] recordEndpoint U t := by
  letI := harmonic_probability (n:=n) (M:=M) hν oneSpring he hs
  have proj : MeasurePreserving Prod.snd (Measure.prod ρ (bathLaw M)) (bathLaw M) :=
    measurePreserving_snd
  filter_upwards [proj.quasiMeasurePreserving.ae
    (record_endpoint_ae (n:=n) (M:=M) hν he hs)] with z hz
  exact (hz z.1 t).symm

/-- R1 (4) on the stationary OU sample. The two distinguished rows
may be different. The right row will include momentum reversal. -/
theorem stationary_wick_pair {t : ℝ} (ht : 0≤t) (p q r s : J → ℝ) :
    let a := oneCoefficientFlow U t p ⬝ᵥ r
    let b := oneCoefficientFlow U t q ⬝ᵥ r
    let e := oneCoefficientFlow U t p ⬝ᵥ s
    let f := oneCoefficientFlow U t q ⬝ᵥ s
    (∫ z : Ω,recordWick U p q (referencePath U z t)*recordWick U r s z.1 ∂μ)=
      6*a^3*f+18*a^2*b*e+18*(p ⬝ᵥ q)*(r ⬝ᵥ s)*a^2 := by
  intro a b e f
  letI := harmonic_probability (n:=n) (M:=M) hν oneSpring he hs
  let G := fun x => wickSecond (p ⬝ᵥ p) a b (chartRead U p x) (chartRead U q x)
  let k := 6*a^3*f+18*a^2*b*e
  let d := 3*(s ⬝ᵥ r)
  have i := record_two_integrable hν he hs ht (record_wick_growth U p q) (record_wick_growth U r s)
  obtain ⟨j,h⟩ := wick_second_mean hν he hs p q a b
  have j' : Integrable (fun x => k+d*G x) ρ := (integrable_const k).add (j.const_mul d)
  obtain ⟨l,h'⟩ := sample_integral (record_endpoint_law hν he hs ht) j'
  have eq : (fun z : Ω => recordWick U p q (referencePath U z t)*recordWick U r s z.1)
      =ᵐ[μ] (fun z => recordWick U p q (recordEndpoint U t z)*recordWick U r s z.1) := by
    filter_upwards [record_path_ae (n:=n) (M:=M) hν he hs t] with z hz
    exact congrArg (fun y => recordWick U p q y*recordWick U r s z.1) hz
  rw [integral_congr_ae eq,integral_prod_symm _ i]
  refine Eq.trans (b:=∫ z,k+d*G (recordEndpoint U t z) ∂μ) ?_ ?_
  · rw [integral_prod_symm _ l]
    exact integral_congr_ae (ae_of_all _ fun w => record_wick_slice hν he hs p q r s t w)
  · rw [h',integral_add (integrable_const k) (j.const_mul d),integral_const_mul,h,integral_const,
      probReal_univ,one_smul]
    unfold k d
    rw [dotProduct_comm s r]
    ring

end
end SlabHeat3D
