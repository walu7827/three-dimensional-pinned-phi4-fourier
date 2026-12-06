import SlabHeat3D.DiagramTransition
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory
open scoped Matrix ComplexConjugate
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Ph" => Phase n M

/-- The indices held fixed in R14 §1. A finite sum may mix different
degrees and different vertex and edge sets. None depends on slab size. -/
structure DiagramShape where
  degree : ℕ
  Vertex : Type*
  Edge : Type*
  [vertices : Fintype Vertex]
  [edges : Fintype Edge]
  [dec : DecidableEq Vertex]

attribute [instance] DiagramShape.vertices DiagramShape.edges DiagramShape.dec

abbrev DiagramShape.Input (a : DiagramShape) (n M : ℕ) [NeZero M] :=
  WickDiagram n M (Fin a.degree) a.Vertex a.Edge

variable (a b : DiagramShape)
local notation "I" => Fin a.degree ⊕ Fin b.degree
local notation "A" => leftLabels (Fin a.degree) (Fin b.degree)

/-- Cost of one partition after allowing for arbitrary harmonic times.
All three costs depend only on the fixed indices and the input bound. -/
def partitionBound (ν L : ℝ) (p : Finpartition (univ : Finset I)) :=
  diagramCost p ν 1 (fun _ : DiagramVertex p (a.Vertex ⊕ b.Vertex) => propagatedCost ν L)
    (fun _ : DiagramEdge p (a.Edge ⊕ b.Edge) => edgeCost ν (propagatedCost ν L))

def covarianceBound (ν L : ℝ) :=
  ∑ p ∈ joinedEven A univ,∑ _ : I → Bool,partitionBound a b ν L p

def differenceBound (ν L : ℝ) :=
  ∑ p ∈ joinedEven A univ,∑ _ : I → Bool,
    ((Fintype.card (DiagramVertex p (a.Vertex ⊕ b.Vertex)):ℝ)+
      Fintype.card (DiagramEdge p (a.Edge ⊕ b.Edge)))*partitionBound a b ν L p

variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one he hs
local notation "H" => referenceGibbs U
local notation "G" => gibbs n M ν 1 ε

variable (X : a.Input n M) (Y : b.Input n M) {L t u : ℝ}
local notation "Z" => harmonicTransition U t (X.test U)
local notation "Yt" => harmonicTransition U u (Y.test U)

theorem two_time_integrable (ht : 0≤t) (hu : 0≤u) (μ : Measure Ph) (law : μ=G ∨ μ=H) :
    Integrable Z μ ∧ Integrable Yt μ ∧ Integrable (fun x => conj (Z x)*Yt x) μ := by
  rw [diagram_transition hν he hs X ht,diagram_transition hν he hs Y hu]
  obtain ⟨r,s,q,_⟩ := tensor_partitions hν zero_le_one he hs 1
    (X.right (physicalEvolution U t)).tensor (Y.right (physicalEvolution U u)).tensor μ law
  exact ⟨r,s,q⟩

/-- R14 (120) at two independent times. Propagation introduces no
extra assumptions on a generated row, edge, or partition. -/
theorem two_time_wick (ht : 0≤t) (hu : 0≤u) (hx : X.admissible) (hy : Y.admissible)
    (x : X.Bounded L) (y : Y.Bounded L) :
    ‖centeredPair G Z Yt/(slabVolume n M:ℂ)‖≤covarianceBound a b ν L ∧
    ‖(centeredPair G Z Yt-centeredPair H Z Yt)/(slabVolume n M:ℂ)‖≤ε*differenceBound a b ν L := by
  rw [diagram_transition hν he hs X ht,diagram_transition hν he hs Y hu]
  exact wick_covariance_bound (X.right (physicalEvolution U t)) (Y.right (physicalEvolution U u))
    hν he hs hx hy (WickDiagram.Bounded.evolve hν he hs x ht)
    (WickDiagram.Bounded.evolve hν he hs y hu)

end
end SlabHeat3D.EulerSum
