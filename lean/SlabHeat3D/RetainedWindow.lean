import SlabHeat3D.GraphPreparation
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
local notation "A₀" => actualGraph (n:=n) (M:=M) hν hg he hs
local notation "R₀" => referenceGraph (n:=n) (M:=M) hν hg he hs
local notation "G₀" => remainingGraph (n:=n) (M:=M) hν hg he hs
local notation "D₀" => otherPath (n:=n) (M:=M) hν hg he hs

/-- Even extension for integration. Only positive times enter the record. -/
def retainedCurve (s : ℝ) :=
  (∫ z, D₀ |s| z ∂μ₀)+(A₀ |s|-R₀ |s|)+G₀ |s|

local notation "K₀" => retainedCurve (n:=n) (M:=M) hν hg he hs

theorem retained_identity (s : ℝ) :
    K₀ s=variationCorrelation n M ν g ε |s|-(R₀ |s|-G₀ |s|) := by
  rw [physical_graph_split hν hg he hs (abs_nonneg s),
    ←reference_graph_difference hν hg he hs]
  unfold retainedCurve
  ring

theorem reference_difference_cont : Continuous (fun s => R₀ s-G₀ s) := by
  rw [reference_graph_eq]
  exact (field_graph_continuous hν hg he hs).sub (remaining_graph_continuous hν hg he hs)

theorem retained_cont (hn : 0<n) : Continuous K₀ := by
  have v : Continuous (fun t => variationCorrelation n M ν g ε |t|) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    have a := variation_continuous_on (M:=M) hν hg he hn (|t|+1).toNNReal
    have b : MapsTo (fun u : ℝ => |u|) {u : ℝ | |u| < |t|+1}
        (Icc 0 ((|t|+1).toNNReal:ℝ)) :=
      fun u h => ⟨abs_nonneg u,le_trans (le_of_lt h) (Real.le_coe_toNNReal _)⟩
    exact (a.comp continuous_abs.continuousOn b).continuousAt
      (continuous_abs.continuousAt.eventually_lt continuousAt_const (lt_add_one |t|))
  rw [show K₀=fun s => variationCorrelation n M ν g ε |s|-(R₀ |s|-G₀ |s|) from
    funext (retained_identity hν hg he hs)]
  exact v.sub ((reference_difference_cont hν hg he hs).comp continuous_abs)

/-- Original net heat derivative per area and duration, for a positive real duration. -/
def heatRate (n M : ℕ) [NeZero M] (ν g ε T : ℝ) :=
  deriv (meanPhysicalHeat n M ν g ε T.toNNReal) 0/(area M*T)

theorem heat_cross_record (hn : 0<n) {T : ℝ} (ht : 0<T) :
    heatRate n M ν g ε T-(1/2-graphRecord K₀ T)=
      -(graphRecord (fun s => R₀ s-G₀ s) T) := by
  have e := (heat_variation_window (M:=M) hν hg he hn
    (T:=T.toNNReal) (Real.toNNReal_pos.mpr ht)).2
  rw [Real.coe_toNNReal T ht.le,intervalIntegral.integral_of_le ht.le,integral_Ioc_eq_integral_Ioo] at e
  have k : (∫ s in Ioo 0 T, (1-s/T)*variationCorrelation n M ν g ε s)=
      graphRecord K₀ T+graphRecord (fun s => R₀ s-G₀ s) T := by
    unfold graphRecord
    rw [←integral_add (graph_record_integrable (retained_cont hν hg he hs hn) T)
      (graph_record_integrable (reference_difference_cont hν hg he hs) T)]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro s ha
    dsimp only
    rw [retained_identity,abs_of_pos ha.1]
    ring
  rw [heatRate,e,k]
  ring


end
end SlabHeat3D
