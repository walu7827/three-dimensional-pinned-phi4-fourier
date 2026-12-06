import SlabHeat3D.ActualGraph
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open ProbabilityTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "VType" => Matrix I I ℝ
local notation "Ω" => PreparedSample n M
local notation "P" => LagPoint n M
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg he hs
local notation "H₀" => physicalHartree n M hν hg he hs
local notation "C₀" => hartreeProfile n M hν hg he hs
local notation "μ₀" => preparedLaw n M ν g ε

def actualPathGraph (s : ℝ) (z : Ω) :=
  pairedGraph U ε (sampleKernel C₀ (actualField ν g ε z)) s

def actualGraph := pairedGraph U ε (actualKernel ν g ε C₀)

/-- All terms except the pure square of the second insertion. -/
def otherPair (z : Ω) (s : ℝ) (d b : I) :=
  let a := actualRate hν hg he hs z
  let L := ppLeg U s d b + firstInsertion U a b s d + deeperReturn hν hg he hs z b s.toNNReal s d
  let D := secondInsertion U a b s d
  L^2+2*L*D+terminalP ν g ε s d z*momentumZ ν g ε s d b z

def otherPath (s : ℝ) (z : Ω) :=
  (∑ b : BathPort M, ∑ d : BathPort M, bathParity b*bathParity d*
    otherPair hν hg he hs z s (heatSite d) (heatSite b))/(2*area M)

def fullPath (ν g ε s : ℝ) (z : Ω) :=
  (∑ b : BathPort M, ∑ d : BathPort M, bathParity b*bathParity d*
    pairedVariation ν g ε s (heatSite d) (heatSite b) z)/(2*area M)

theorem full_path_split {s : ℝ} (ht : 0≤s) (z : Ω) :
    fullPath ν g ε s z=otherPath hν hg he hs s z+actualPathGraph hν hg he hs s z := by
  unfold actualPathGraph
  rw [←square_graph U ε C₀ (actual_field_cont hν hg he z) ht]
  unfold fullPath otherPath insertionSquare
  rw [←add_div,←Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro b _
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d _
  have k := momentum_iteration hν hg he hs z (heatSite d) (heatSite b)
    (T:=s.toNNReal) (t:=s) ⟨ht,by simp [Real.coe_toNNReal s ht]⟩
  unfold pairedVariation
  rw [k]
  unfold otherPair actualRate
  ring

include hν hg he in
theorem full_path_integral {s : ℝ} (ht : 0≤s) :
    Integrable (fullPath (n:=n) (M:=M) ν g ε s) μ₀ ∧
    (∫ z, fullPath ν g ε s z ∂μ₀)=variationCorrelation n M ν g ε s := by
  have m (b d : BathPort M) : Integrable (fun z => bathParity b*bathParity d*
      pairedVariation ν g ε s (heatSite d) (heatSite b) z) μ₀ := by
    obtain ⟨a,c⟩ := variation_moments hν hg he ht (n:=n) (heatSite d) (heatSite b)
    exact (a.add c).const_mul _
  have p := fun b => integrable_finset_sum Finset.univ (fun d _ => m b d)
  refine ⟨(integrable_finset_sum Finset.univ (fun b _ => p b)).div_const _,?_⟩
  unfold fullPath variationCorrelation
  rw [integral_div,integral_finset_sum _ (fun b _ => p b)]
  simp_rw [fun b => integral_finset_sum Finset.univ (fun d _ => m b d), integral_const_mul]

theorem other_path_integral {s : ℝ} (ht : 0≤s) :
    Integrable (otherPath (n:=n) (M:=M) hν hg he hs s) μ₀ ∧
    (∫ z, otherPath hν hg he hs s z ∂μ₀)=
      variationCorrelation n M ν g ε s-actualGraph (n:=n) (M:=M) hν hg he hs s := by
  have e : otherPath (n:=n) (M:=M) hν hg he hs s=
      fun z => fullPath ν g ε s z-actualPathGraph hν hg he hs s z := by
    funext z
    rw [full_path_split hν hg he hs ht,add_sub_cancel_right]
  obtain ⟨a,b⟩ := full_path_integral (n:=n) (M:=M) hν hg he ht
  have d : Integrable (actualPathGraph hν hg he hs s) μ₀ ∧
      (∫ z, actualPathGraph hν hg he hs s z ∂μ₀)=actualGraph (n:=n) (M:=M) hν hg he hs s :=
    actual_graph_integral hν hg he U C₀ s
  rw [e]
  exact ⟨a.sub d.1, by rw [integral_sub a d.1,b,d.2]⟩


end
end SlabHeat3D
