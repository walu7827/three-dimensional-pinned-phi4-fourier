import SlabHeat3D.WickDiagrams
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
variable {V E W D : Type*}

variable {k l : ℕ} [Fintype V] [DecidableEq V] [Fintype E]
  [Fintype W] [DecidableEq W] [Fintype D]
  (X : WickDiagram n M (Fin k) V E) (Y : WickDiagram n M (Fin l) W D)
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg he hs
local notation "G" => gibbs n M ν g ε
local notation "H" => referenceGibbs U
local notation "A" => leftLabels (Fin k) (Fin l)
local notation "B" => X.paired Y
local notation "Z" => energyAppellTensor 1 H X.tensor
local notation "F" => energyAppellTensor 1 H Y.tensor

/-- The centered covariance of the two original Wick tests, with
all site sums, is the sum of their joined even partition terms. -/
theorem diagram_covariance (μ : Measure (Phase n M)) (law : μ=G ∨ μ=H) :
    centeredPair μ Z F=
      ∑ p ∈ joinedEven A univ,∑ c,
        sitePartition p μ H A c (B).r (B).a (B).d (B).weight (B).matrix ((B).column c) := by
  rw [(tensor_partitions hν hg he hs 1 X.tensor Y.tensor μ law).2.2.2]
  apply sum_congr rfl
  intro p _
  rw [←tensor_site_sum B μ H A p,
    ←(Equiv.sumArrowEquivProdArrow (Fin k) (Fin l) J).symm.sum_comp,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro t _
  rw [paired_tensor]
  rfl

variable (p : Finpartition (univ : Finset (Fin k ⊕ Fin l))) (c : Fin k ⊕ Fin l → Bool)
local notation "T" => partitionMatrix p
def diagramTerm (μ ρ : Measure (Phase n M)) :=
  sitePartition p μ ρ A c (B).r (B).a (B).d (B).weight (B).matrix ((B).column c)

def diagramCost (ν g : ℝ) (P : DiagramVertex p (V ⊕ W) → ℝ)
    (C : DiagramEdge p (E ⊕ D) → ℝ) :=
  (∏ v,P v*vertexCost ν g (Fintype.card (extraSite p v)))*(∏ e,C e)

/-- The graph conditions in the Euler estimate follow from the two
input diagrams. Only the numerical matrix and diagonal bounds remain. -/
theorem site_partition_comparison (hx : X.admissible) (hy : Y.admissible)
    (hp : p ∈ joinedEven A univ)
    {P : DiagramVertex p (V ⊕ W) → ℝ} {C : DiagramEdge p (E ⊕ D) → ℝ}
    (w : ∀ v i,‖diagramWeight p (B).weight v i‖≤P v)
    (h : ∀ e,‖energyOp (T H H A c (B).matrix ((B).column c) e)‖≤C e)
    (m : ∀ e,‖energyOp (T G H A c (B).matrix ((B).column c) e)‖≤C e)
    (d : ∀ e,‖energyOp (T G H A c (B).matrix ((B).column c) e-
      T H H A c (B).matrix ((B).column c) e)‖≤ε*C e) :
    ‖diagramTerm X Y p c G H/(slabVolume n M:ℂ)‖≤diagramCost p ν g P C ∧
    ‖(diagramTerm X Y p c G H-diagramTerm X Y p c H H)/(slabVolume n M:ℂ)‖≤
      ((Fintype.card (DiagramVertex p (V ⊕ W)):ℝ)+Fintype.card (DiagramEdge p (E ⊕ D)))*
        (ε*diagramCost p ν g P C) := by
  letI := gibbs_probability (n:=n) (M:=M) hν hg he
  letI := harmonic_probability (n:=n) (M:=M) hν hg he hs
  obtain ⟨conn,even⟩ := partition_graph p X.r Y.r X.a X.d Y.a Y.d hx.1 hy.1 hx.2 hy.2 hp
  simp only [joinedEven,mem_filter] at hp
  obtain ⟨b,hb,⟨i,_⟩,_⟩ := mem_joined.mp hp.1
  letI : Nonempty (DiagramVertex p (V ⊕ W)) := ⟨.inl ((B).r i)⟩
  unfold diagramTerm
  rw [site_partition_graph p G H A c (B).r (B).a (B).d (B).weight (B).matrix ((B).column c) hp.2,
      site_partition_graph p H H A c (B).r (B).a (B).d (B).weight (B).matrix ((B).column c) hp.2]
  letI : DecidableEq (DiagramEdge p (E ⊕ D)) := Classical.typeDecidableEq _
  exact physical_graph_comparison hν hg he hs (diagramLeg p (B).r (B).a) even conn
    (diagramComponent p c) w h m d

end
end SlabHeat3D.EulerSum
