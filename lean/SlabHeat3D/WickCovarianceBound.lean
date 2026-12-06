import SlabHeat3D.DiagramBounds
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {n M k l : ℕ} [NeZero M] {V E W D : Type*}
  [Fintype V] [DecidableEq V] [Fintype E] [Fintype W] [DecidableEq W] [Fintype D]
  (X : WickDiagram n M (Fin k) V E) (Y : WickDiagram n M (Fin l) W D)
variable {ν ε L : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one he hs
local notation "G" => gibbs n M ν 1 ε
local notation "H" => referenceGibbs U
local notation "A" => leftLabels (Fin k) (Fin l)
local notation "I" => Fin k ⊕ Fin l
local notation "Z" => energyAppellTensor 1 H X.tensor
local notation "F" => energyAppellTensor 1 H Y.tensor

/-- R14 (120), centered comparison for two fixed Wick diagrams.
The right sides use only the fixed graph sizes, ν and the input bound L.
In particular all physical covariance matrices, their differences,
the connected cuts, the even degrees and the Euler trace have been
discharged. Propagation and the extra force action are separate steps. -/
theorem wick_covariance_bound (hx : X.admissible) (hy : Y.admissible)
    (x : X.Bounded L) (y : Y.Bounded L) :
    let C := fun p : Finpartition (univ : Finset I) =>
      diagramCost p ν 1 (fun _ : DiagramVertex p (V ⊕ W) => L)
        (fun _ : DiagramEdge p (E ⊕ D) => edgeCost ν L)
    let N := fun p : Finpartition (univ : Finset I) =>
      (Fintype.card (DiagramVertex p (V ⊕ W)):ℝ)+Fintype.card (DiagramEdge p (E ⊕ D))
    ‖centeredPair G Z F/(slabVolume n M:ℂ)‖≤
      ∑ p ∈ joinedEven A univ,∑ _ : I → Bool,C p ∧
    ‖(centeredPair G Z F-centeredPair H Z F)/(slabVolume n M:ℂ)‖≤
      ε*(∑ p ∈ joinedEven A univ,∑ _ : I → Bool,N p*C p) := by
  intro C N
  have b (p : Finpartition (univ : Finset I)) (hp : p ∈ joinedEven A univ) (c : I → Bool) :=
    site_partition_comparison X Y hν zero_le_one he hs p c hx hy hp
      (diagram_weight_bound p _ (x.paired y))
      (fun e => (diagram_matrix_bound p A c _ hν he hs (x.paired y) e).1)
      (fun e => (diagram_matrix_bound p A c _ hν he hs (x.paired y) e).2.1)
      (fun e => (diagram_matrix_bound p A c _ hν he hs (x.paired y) e).2.2)
  rw [diagram_covariance X Y hν zero_le_one he hs G (.inl rfl),
    diagram_covariance X Y hν zero_le_one he hs H (.inr rfl)]
  constructor
  · simp only [sum_div]
    exact (norm_sum_le _ _).trans (sum_le_sum fun p hp =>
      (norm_sum_le _ _).trans (sum_le_sum fun c _ => (b p hp c).1))
  · simp only [←sum_sub_distrib,sum_div,mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun p hp =>
      (norm_sum_le _ _).trans (sum_le_sum fun c _ => ?_))
    exact (b p hp c).2.trans_eq (mul_left_comm _ _ _)

end
end SlabHeat3D.EulerSum
