import SlabHeat3D.DiagramRows
import SlabHeat3D.PhysicalEvolution
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory
open scoped Matrix ComplexConjugate
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Sq" => Matrix J J ℂ

private def coord (b : Bool) (i : S) : J := if b then .inr i else .inl i

/-- Restrict a full physical matrix to one input and one output component. -/
private theorem component_op (T : Sq) (a b : Bool) :
    ‖energyOp (fun i j => T (coord a i) (coord b j))‖≤‖energyOp T‖ := by
  apply energy_op_bound _ (norm_nonneg _)
  intro v
  let y : J → ℂ := if b then Sum.elim 0 v else Sum.elim v 0
  have size : cLength y=cLength v := by
    unfold cLength cMass
    rw [Fintype.sum_sum_type]
    cases b <;> simp [y]
  let z := fun i => ∑ j,T i j*y j
  have sub : cLength (fun i => z (coord a i))≤cLength z := by
    apply Real.sqrt_le_sqrt
    unfold cMass
    rw [Fintype.sum_sum_type (f:=fun i => ‖z i‖^2)]
    cases a
    · exact le_add_of_nonneg_right (sum_nonneg fun i _ => sq_nonneg _)
    · exact le_add_of_nonneg_left (sum_nonneg fun i _ => sq_nonneg _)
  have e (i : S) : (∑ j,T (coord a i) (coord b j)*v j)=z (coord a i) := by
    unfold z
    rw [Fintype.sum_sum_type (f:=fun j => T (coord a i) j*y j)]
    cases b <;> simp [y,coord]
  simp_rw [e]
  exact sub.trans ((energy_op_action T y).trans_eq (by rw [size]))

variable {α V E : Type*} {X : WickDiagram n M α V E} {L : ℝ}

/-- Split the product only by the two physical components. No
entrywise absolute sum or dimension-dependent factor is needed. -/
theorem WickDiagram.Bounded.right {T : Sq} {C : ℝ} (x : X.Bounded L)
    (h : ‖energyOp T‖≤C) : (X.right T).Bounded (max L (L*C+L*C)) := by
  refine ⟨x.one.trans (le_max_left _ _),fun v i => (x.weight v i).trans (le_max_left _ _),
    fun e => (x.matrix e).trans (le_max_left _ _),?_⟩
  intro c i
  have b (t : Bool) := (component_op T t (c i)).trans h
  have q := op_add_bound (op_product (x.column (fun _ => false) i) (b false))
    (op_product (x.column (fun _ => true) i) (b true))
  refine le_trans ?_ (le_max_right _ _)
  have e : (X.right T).column c i=fun u v =>
      (∑ j,X.row i u (.inl j)*T (.inl j) (coord (c i) v))+
      ∑ j,X.row i u (.inr j)*T (.inr j) (coord (c i) v) := by
    funext u v
    exact Fintype.sum_sum_type (fun j => X.row i u j*T j (coord (c i) v))
  rw [e]
  exact q

def propagatedCost (ν L : ℝ) := max L (L*evolutionCost ν+L*evolutionCost ν)

variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one he hs

theorem WickDiagram.Bounded.evolve (x : X.Bounded L) {t : ℝ} (ht : 0≤t) :
    (X.right (physicalEvolution U t)).Bounded (propagatedCost ν L) :=
  x.right (physical_evolution_bound hν he hs ht)

end
end SlabHeat3D.EulerSum
