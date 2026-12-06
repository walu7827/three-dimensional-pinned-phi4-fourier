import SlabHeat3D.VertexComparison
namespace SlabHeat3D
namespace EulerSum
open Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {n M : ℕ} [NeZero M]

variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg he hs
local notation "G" => gibbs n M ν g ε
local notation "H" => referenceGibbs U

variable {V E : Type*} [Fintype V] [DecidableEq V] [Nonempty V] [Fintype E] [DecidableEq E]
  {K : V → Type*} [∀ v,Fintype (K v)] [∀ v,DecidableEq (K v)]
  {a b : E → V} (leg : ∀ e,Option (K (a e)))
  (even : AllEven a b univ) (conn : Connected a b)
  (component : ∀ v,Option (K v) → Bool)
  {w : V → Site n M → ℂ} {D : V → ℝ} (d : ∀ v p,‖w v p‖≤D v)
  {A A' : E → Site n M → Site n M → ℂ} {C : E → ℝ}
  (c : ∀ e,‖energyOp (A e)‖≤C e) (c' : ∀ e,‖energyOp (A' e)‖≤C e)
  (dc : ∀ e,‖energyOp (A' e-A e)‖≤ε*C e)

include even conn d c c' dc in
/-- The signed estimate for a connected partition term in R14 (120).
The vertex factors are the actual and reference site cumulants. The
remaining hypotheses concern the edge matrices and the graph itself.
Identification and summation of the centered Wick partitions are separate. -/
theorem physical_graph_comparison :
    let f := fun v => physicalVertex G (component v) (w v)
    let h := fun v => physicalVertex H (component v) (w v)
    let bound := (∏ v,D v*vertexCost ν g (Fintype.card (K v)))*(∏ e,C e)
    ‖blockGraph a b leg A' f/(slabVolume n M:ℂ)‖≤bound ∧
    ‖(blockGraph a b leg A' f-blockGraph a b leg A h)/(slabVolume n M:ℂ)‖≤
      ((Fintype.card V:ℝ)+Fintype.card E)*(ε*bound) := by
  have t (v) := physical_vertex_bound hν hg he hs (component v) (d v)
    (show (1:ℝ) ∈ Set.Icc 0 1 from ⟨zero_le_one,le_rfl⟩)
  have u (v) := physical_vertex_bound hν hg he hs (component v) (d v)
    (show (0:ℝ) ∈ Set.Icc 0 1 from ⟨le_rfl,zero_le_one⟩)
  simp_rw [static_law_actual] at t
  simp_rw [static_law_harmonic hν hg he hs] at u
  exact ⟨block_graph_bound a b leg _ _ even conn c' t,
    block_graph_difference a b leg _ _ even conn _ _ c c' dc u t
      (fun v => physical_vertex_difference hν hg he hs (component v) (d v))⟩

end
end EulerSum
end SlabHeat3D
