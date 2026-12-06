import SlabHeat3D.DiagramWeights
import SlabHeat3D.PairContractionSum
namespace SlabHeat3D.EulerSum
open Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {α : Type*} [Fintype α] [DecidableEq α] (p : Finpartition (univ : Finset α))

open MeasureTheory
variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M
variable (μ H : Measure (Phase n M)) (A : Finset α) (c : α → Bool)

variable {V E : Type*} [Fintype E] [Fintype V] [DecidableEq V]
  (r : α → V) (a d : E → V) (w : V → Site n M → ℂ)
  (T : E → Site n M → Site n M → ℂ) (R : α → Site n M → Site n M → ℂ)

/-- One partition in (120) at fixed position/momentum choices, with
the original vertex and occurrence sums still separate. -/
def sitePartition :=
  ∑ f : V → S,∑ z : α → S,
    ((∏ i,w i (f i))*(∏ e,T e (f (a e)) (f (d e))))*
    (∏ i,R i (f (r i)) (z i))*
    ∏ b ∈ p.parts,(wickBlock μ H (fun j => siteField (c j) (z j)) A b:ℂ)

def pairEntry (b : PairBlock p) (y : Site n M × Site n M) (i j : Site n M) :=
  (R (firstPair p b) i y.1*R (lastPair p b) j y.2)*pairCov p μ H A c b y.1 y.2

def partitionMatrix :=
  diagramMatrix p T R (sumPairMatrix p (pairEntry p μ H A c R))

variable [IsProbabilityMeasure μ]

/-- R11 §2 in R14 (120). Pairs become contracted matrix edges.
Larger blocks become vertices with the original coordinate cumulant.
This is an equality of the full signed sums. -/
theorem site_partition_graph (ev : ∀ b ∈ p.parts,Even b.card) :
    sitePartition p μ H A c r a d w T R=
      blockGraph (diagramStart p r a) (diagramEnd p r d) (diagramLeg p r a)
        (partitionMatrix p μ H A c T R)
        (fun i => physicalVertex μ (diagramComponent p c i) (diagramWeight p w i)) := by
  unfold sitePartition partitionMatrix
  apply contract_pair_sites p r a d T R (pairEntry p μ H A c R)
  intro f z y u v
  dsimp only [u,v,y,diagramProduct]
  rw [diagram_vertices p μ H A c w ev,diagram_edges,product_over_legs p
    (fun i => R i (f (r i)) (z i)),product_over_blocks]
  simp_rw [pair_weight,pairEntry,group_pair]
  simp only [prod_mul_distrib]
  ring

end
end SlabHeat3D.EulerSum
