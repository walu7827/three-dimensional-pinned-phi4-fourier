import SlabHeat3D.Return42Graph
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter
open scoped Matrix ComplexConjugate Topology Interval
open PacketTopology ProbabilityTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Sq" => Matrix J J ℂ
set_option synthInstance.maxSize 8192
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one he hs

/-- Restrict a position row to either physical column block, preserving
the full operator bound. This is used for both the edge and the last leg. -/
theorem position_columns (A : Sq) (b : Bool) :
    ‖energyOp (fun i j => A (.inl i) (if b then .inr j else .inl j))‖≤‖energyOp A‖ := by
  apply energy_op_bound _ (norm_nonneg _)
  intro v
  let y : J → ℂ := if b then Sum.elim 0 v else Sum.elim v 0
  have len : cLength y=cLength v := by
    unfold cLength cMass
    rw [Fintype.sum_sum_type]
    cases b <;> simp [y]
  have h := energy_op_action A y
  rw [len] at h
  apply le_trans _ h
  apply Real.sqrt_le_sqrt
  unfold cMass
  rw [Fintype.sum_sum_type (f:=fun i => ‖∑ j,A i j*y j‖^2)]
  apply le_add_of_le_of_nonneg _ (sum_nonneg fun _ _ => sq_nonneg _)
  exact le_of_eq (sum_congr rfl fun i _ => by
    rw [Fintype.sum_sum_type (f:=fun j => A (.inl i) j*y j)]
    cases b <;> simp [y])

def graph42Cost (ν K : ℝ) := max 1 (max (6*K) (evolutionCost ν))

theorem graph42_bound {d : S → ℂ} {K t : ℝ} (hd : ∀ i,‖d i‖≤K) (ht : 0≤t) :
    (graph42 d (physicalEvolution U t)).Bounded (graph42Cost ν K) := by
  have one : 1≤graph42Cost ν K := le_max_left _ _
  have ev (b : Bool) := (position_columns (physicalEvolution U t) b).trans
    ((physical_evolution_bound hν he hs ht).trans
      (show evolutionCost ν≤graph42Cost ν K from (le_max_right _ _).trans (le_max_right _ _)))
  refine ⟨one,?_,fun _ => ev true,?_⟩
  · intro v i
    change ‖if v=0 then 6*d i else 1‖≤_
    split
    · rw [norm_mul,show ‖(6:ℂ)‖=6 by norm_num]
      exact (mul_le_mul_of_nonneg_left (hd i) (by norm_num : (0:ℝ)≤6)).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    · rwa [norm_one]
  · intro c i
    change ‖energyOp (fun x y => (if i=3 then physicalEvolution U t (.inl x)
      else (1 : Sq) (.inl x)) (if c i then .inr y else .inl y))‖≤_
    by_cases a : i=3
    · simpa only [if_pos a] using ev (c i)
    · have idb : ‖energyOp (1 : Sq)‖≤1 := by
        apply energy_op_bound _ zero_le_one
        intro v
        simp [Matrix.one_apply,ite_mul]
      simpa only [if_neg a] using
        (position_columns (1 : Sq) (c i)).trans (idb.trans one)

end
end SlabHeat3D.EulerSum
