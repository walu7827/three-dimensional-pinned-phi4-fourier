import SlabHeat3D.RecordReversal
import SlabHeat3D.RecordSitePair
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

/-- R1 (4) before dividing by area or integrating over a+b+u=s. -/
def referenceRecordPair (W : Root) (c : Field n M) (a b u : ℝ) :=
  ∫ x,harmonicTransition W u (hartreePerturbation c (recordSource W a)) (momentumReverse x)*
    hartreePerturbation c (recordSource W b) x ∂referenceGibbs W

def quadraticSiteSum (W : Root) (C : Mat) (a b : ℝ) :=
  ∑ ij : I × I,18*recordD W a ij.1*recordD W b ij.2*C (.inl ij.1) (.inl ij.2)^2

/-- All three signed Wick pairings of the actual R1 integrand, with the
first two in exactly the form integrated in R5 (40). -/
theorem reference_record_pair {a b u : ℝ} (ha : 0≤a) (hb : 0≤b) (hu : 0≤u) :
    Integrable (fun x => harmonicTransition U u (hartreePerturbation vH (recordSource U a))
      (momentumReverse x)*hartreePerturbation vH (recordSource U b) x) ρ ∧
    referenceRecordPair U vH a b u=
      quarticSiteSum (nativeTwoTime U K⁻¹ u) (instantRecord U a) (instantRecord U b)+
      quadraticSiteSum U (nativeTwoTime U K⁻¹ u) a b := by
  let f := hartreePerturbation vH (recordSource U a)
  let g := hartreePerturbation vH (recordSource U b)
  have e : (fun z : Ω => f (referencePath U z u)*g (momentumReverse z.1))=
      fun z => ∑ ij,recordSiteProduct U a b u ij z := by
    funext z
    rw [Fintype.sum_prod_type]
    simp only [f,g,record_force_sum hν he hs ha,record_force_sum hν he hs hb,
      site_wick_reverse hν he hs,neg_mul_neg,recordSiteProduct,Complex.ofReal_mul]
    rw [sum_mul]
    simp_rw [mul_sum]
  have i (ij : I × I) := record_site_integrable hν he hs a b hu ij
  have k : Integrable (fun z : Ω => f (referencePath U z u)*g (momentumReverse z.1)) μ := by
    rw [e]
    exact integrable_finset_sum _ fun ij _ => i ij
  obtain ⟨j,h⟩ := record_reverse_pair hν he hs k
  refine ⟨j,h.trans ?_⟩
  rw [e,integral_finset_sum _ (fun ij _ => i ij),quarticSiteSum,quadraticSiteSum,←sum_add_distrib]
  exact sum_congr rfl fun ij _ => record_site_pair hν he hs ha hb hu ij.1 ij.2

end
end SlabHeat3D
