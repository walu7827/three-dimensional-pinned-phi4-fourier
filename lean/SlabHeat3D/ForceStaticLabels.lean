import SlabHeat3D.ForceStaticDifference
import SlabHeat3D.StaticRankBounds
import SlabHeat3D.RowTaylor
import SlabHeat3D.GibbsDegreeParity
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

def forceStaticLabels (c : Field n M) (loc : Bool → I) (b : Bool) (x : Ph) :=
  if b then centeredCubic c (loc b) x else x.1 (loc b)

def forceLabelCost (ν : ℝ) := 4+12*(1/ν^2)

theorem force_static_test (loc : Bool → I) (b : Bool) :
    SiteTest (loc b) (forceLabelCost ν) (forceStaticLabels C loc b) := by
  cases b with
  | false =>
    exact (site_position_test _).enlarge (le_add_of_nonneg_right (by positivity))
  | true =>
    let i := loc true
    have h := (site_monomial_test i 3 0 (by decide) 1).add
      (site_monomial_test i 1 0 (by decide) (-3*C i))
    have p := (physical_hartree_self_consistent (n:=n) (M:=M) hν unitSpring he hs).1 i
    have l : 4*|(1:ℝ)|+4*|(-3*C i)|≤forceLabelCost ν := by
      rw [abs_one,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<3),abs_of_pos p.1]
      unfold forceLabelCost
      linarith [p.2]
    simpa [forceStaticLabels,centeredCubic,i,sub_eq_add_neg] using h.enlarge l

omit [NeZero M] in
theorem force_connected_pair (m : Measure Ph) [IsProbabilityMeasure m] (c : Field n M)
    (loc : Bool → I) (z : (∫ x : Ph,x.1 (loc false) ∂m)=0) :
    jointCumulant m (forceStaticLabels c loc) univ=
      ∫ x,centeredCubic c (loc true) x*x.1 (loc false) ∂m := by
  let f := forceStaticLabels c loc
  let L := labelMoment m f
  have h : L ∅=1 := by simp [L,labelMoment]
  have a := congrFun (reciprocal_moment_identity L h) ∅
  have r : reciprocalMoment L ∅=1 := by simpa [subsetProduct,emptyCoefficient,h] using a
  have u : L {false}=0 := by simpa [L,labelMoment,f,forceStaticLabels] using z
  change partitionCumulant L univ=_
  rw [show (univ : Finset Bool)=insert false {true} by decide,
    inserted_label_cumulant _ (by simp),subsetProduct,
    show ({true} : Finset Bool).powerset={∅,{true}} by decide]
  simp [u,r]
  simp [L,labelMoment,f,forceStaticLabels,mul_comm]

theorem force_static_endpoints (loc : Bool → I) :
    let f := fun t => jointCumulant (staticLaw ν 1 ε C t) (forceStaticLabels C loc) univ
    f 1-f 0=forceStaticDifference W C ν ε (loc true) (loc false) := by
  letI := gibbs_probability (n:=n) (M:=M) hν unitSpring he
  letI := harmonic_probability (n:=n) (M:=M) hν unitSpring he hs
  have a (j : I) : (∫ x : Ph,x.1 j ∂G)=0 := by
    have h := (sample_integral (physical_gibbs_global_sign ν 1 ε)
      (physical_temperate_integrable hν unitSpring he (phase_position_temperate j)).1).2
    change (∫ x : Ph, -x.1 j ∂G)=∫ x : Ph,x.1 j ∂G at h
    rw [integral_neg] at h
    linarith
  have b (j : I) : (∫ x : Ph,x.1 j ∂ρ)=0 := by
    have h := record_parts hν he hs (qrow j) (Function.HasTemperateGrowth.const (1:ℝ))
    simpa [site_read hν he hs] using h
  obtain ⟨l,k,_⟩ := hartree_cumulant_variations hν unitSpring he hs univ
    (univ_nonempty (α:=Bool)) (forceStaticLabels C loc) (fun i => (force_static_test hν he hs loc i).growth)
  dsimp only
  rw [k,l,force_connected_pair G C loc (a _),force_connected_pair ρ C loc (b _)]
  rfl

end
end SlabHeat3D
