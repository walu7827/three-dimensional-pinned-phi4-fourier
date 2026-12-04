import SlabHeat3D.WickTracks
import SlabHeat3D.MovingTracks
import SlabHeat3D.GraphAverage
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open Set
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "VType" => Matrix I I ℝ

open ProbabilityTheory
local notation "P" => LagPoint n M

theorem paired_integrable (V : VType) {K : P → P → P → P → ℝ} (w : PairIndex n M)
    (c : Continuous (pairedTerm V K w)) (u : ℝ) :
    IntegrableOn (fun p => pairedTerm V K w (u,p)) (trackDomain u) :=
  track_integrable (c.comp (continuous_const.prodMk continuous_id)) u

theorem paired_graph_continuous (V : VType) (ε : ℝ) {K : P → P → P → P → ℝ}
    (c : ∀ w, Continuous (pairedTerm V K w)) : Continuous (pairedGraph V ε K) := by
  unfold pairedGraph
  exact continuous_const.mul (continuous_finset_sum _ fun w _ => track_continuous (c w))

theorem paired_graph_difference (V : VType) (ε u : ℝ) :
    pairedGraph V ε (fourCovariances (lagKernel V)) u-
      pairedGraph V ε (remainingCovariances (lagKernel V)) u=orderedGraph V ε u := by
  unfold pairedGraph orderedGraph pairFactor
  rw [←mul_sub,←Finset.sum_sub_distrib]
  have f (w : PairIndex n M) :
      (∫ z in trackDomain u, pairedTerm V (fourCovariances (lagKernel V)) w (u,z))-
      (∫ z in trackDomain u, pairedTerm V (remainingCovariances (lagKernel V)) w (u,z))=
      4*(∫ z in trackDomain u, orderedTerm V w u z.1 z.2.1 z.2.2.1 z.2.2.2) := by
    rw [←integral_sub (paired_integrable V w (paired_continuous V w).1 u)
      (paired_integrable V w (paired_continuous V w).2 u)]
    simp_rw [paired_difference,integral_const_mul]
  simp_rw [f]
  rw [←Finset.mul_sum]
  ring

variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg hε hs
local notation "Λ" => lagFieldLaw (n := n) (M := M) hν hg hε hs
local notation "C₀" => hartreeProfile n M hν hg hε hs

/-- Expectation is taken for the four fixed observations before time
integration. This only uses cylinder laws, never sample path regularity. -/
def fieldKernel (a b c d : P) :=
  ∫ x, centeredFour (fun p : P => C₀ p.2) a b c d x ∂Λ

def fieldGraph : ℝ → ℝ := pairedGraph U ε (fieldKernel hν hg hε hs)
def remainingGraph : ℝ → ℝ := pairedGraph U ε (remainingCovariances (lagKernel U))

theorem field_kernel_eq :
    fieldKernel (n := n) (M := M) hν hg hε hs=fourCovariances (lagKernel U) :=
  funext fun a => funext fun b => funext fun c => funext fun d => (field_four hν hg hε hs a b c d).2

theorem field_graph_continuous :
    Continuous (fieldGraph (n := n) (M := M) hν hg hε hs) := by
  rw [fieldGraph,field_kernel_eq]
  exact paired_graph_continuous U ε fun w => (paired_continuous U w).1

theorem remaining_graph_continuous :
    Continuous (remainingGraph (n := n) (M := M) hν hg hε hs) :=
  paired_graph_continuous U ε fun w => (paired_continuous U w).2

theorem field_graph_difference (u : ℝ) :
    fieldGraph (n := n) (M := M) hν hg hε hs u-remainingGraph (n := n) (M := M) hν hg hε hs u=orderedGraph U ε u := by
  rw [fieldGraph,field_kernel_eq,remainingGraph,paired_graph_difference]

theorem field_middle_difference {z a b : ℝ} (ha : 0<a) (hab : a≤b) (hz : 0<z) :
    graphAverage (fieldGraph (n := n) (M := M) hν hg hε hs) z a b-
      graphAverage (remainingGraph (n := n) (M := M) hν hg hε hs) z a b=orderedMiddle U ε z a b := by
  rw [graph_average_sub (field_graph_continuous (n := n) (M := M) hν hg hε hs)
    (remaining_graph_continuous (n := n) (M := M) hν hg hε hs) ha hab hz]
  simp_rw [field_graph_difference]
  rfl


end
end SlabHeat3D
