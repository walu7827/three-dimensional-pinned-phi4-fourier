import SlabHeat3D.SlabOperatorNorm
import SlabHeat3D.InputPairBound
namespace SlabHeat3D
namespace EulerSum
open Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {V E I : Type*} [DecidableEq V] [DecidableEq E]

/-- One register per vertex. An empty register is the single blank basis state.
Unused registers therefore contribute no multiplicity. -/
abbrev Memory (V I : Type*) := V → Option I

abbrev Wave (V I : Type*) := I → Memory V I → ℂ

variable [DecidableEq I]

/-- For fixed active label i, check the old register and write the new one.
The four cases are first copy, repeat check, final erasure and a single visit. -/
def visit (x : V) (before after : Finset V) (w : I → ℂ) (f : Wave V I) : Wave V I :=
  fun i m => if m x=(if x ∈ before then some i else none) then
    (if x ∈ before then 1 else w i) *
      f i (Function.update m x (if x ∈ after then some i else none))
    else 0

variable [Fintype V] [Fintype I]

def mass (f : Wave V I) := ∑ i,∑ m,‖f i m‖^2

omit [DecidableEq I] [Fintype V] [Fintype I] in
private theorem write_injective (x : V) (u v : Option I) :
    Set.InjOn (fun m : Memory V I => Function.update m x v) {m | m x=u} := by
  intro f hf g hg h
  funext y
  by_cases e : y=x
  · subst y
    exact Eq.trans hf (Eq.symm hg)
  · simpa [e] using congrFun h y

private theorem register_bound (x : V) (u v : Option I) (z : ℂ) (f : Memory V I → ℂ) :
    (∑ m : Memory V I,‖if m x=u then z*f (Function.update m x v) else 0‖^2) ≤
      ‖z‖^2 * ∑ m,‖f m‖^2 := by
  let s := univ.filter (fun m : Memory V I => m x=u)
  let g := fun m : Memory V I => Function.update m x v
  have h : Set.InjOn g (s : Set (Memory V I)) := by
    simpa [s,g] using write_injective x u v
  have b := sum_le_sum_of_subset_of_nonneg (subset_univ (s.image g))
    (f:=fun m => ‖f m‖^2) (fun _ _ _ => sq_nonneg _)
  rw [sum_image h] at b
  refine le_trans ?_ (mul_le_mul_of_nonneg_left b (sq_nonneg ‖z‖))
  rw [mul_sum]
  unfold s
  rw [sum_filter]
  exact sum_le_sum fun m _ => by by_cases e : m x=u <;> simp [e,g,mul_pow]

theorem visit_mass (x : V) (before after : Finset V) {w : I → ℂ} {C : ℝ}
    (h : ∀ i,‖w i‖≤C) (f : Wave V I) :
    mass (visit x before after w f) ≤ (if x ∈ before then 1 else C)^2*mass f := by
  unfold mass
  rw [mul_sum]
  refine sum_le_sum fun i _ => (register_bound x _ _ _ (f i)).trans ?_
  apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun _ _ => sq_nonneg _)
  apply pow_le_pow_left₀ (norm_nonneg _)
  split <;> simp_all

/-- The matrix acts on the active label alone. -/
def crossEdge (A : I → I → ℂ) (f : Wave V I) : Wave V I :=
  fun i m => ∑ j,A i j*f j m

theorem edge_mass {A : I → I → ℂ} {C : ℝ} (h : ‖energyOp A‖≤C) (f : Wave V I) :
    mass (crossEdge A f) ≤ C^2*mass f := by
  unfold mass
  rw [sum_comm, sum_comm (f:=fun i m => ‖f i m‖^2),mul_sum]
  refine sum_le_sum fun m _ => ?_
  have t := (energy_op_action A (fun j => f j m)).trans
    (mul_le_mul_of_nonneg_right h (coeff_nonneg _))
  simpa only [mul_pow,c_length_sq] using pow_le_pow_left₀ (coeff_nonneg _) t 2

/-- An edge traversed backwards is transposed without conjugating its entries. -/
theorem transpose_bound {A : I → I → ℂ} {C : ℝ} (h : ‖energyOp A‖≤C) :
    ‖energyOp (fun i j => A j i)‖≤C := by
  have p := (norm_nonneg _).trans h
  have b : PairBound A C := by
    intro x y
    have e : cPair A x y=∑ i,x i*(∑ j,A i j*y j) := by
      simp only [cPair,mul_sum,mul_assoc]
    rw [e]
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_mul]
    refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_
    have d := (energy_op_action A y).trans (mul_le_mul_of_nonneg_right h (coeff_nonneg _))
    exact (mul_le_mul_of_nonneg_left d (coeff_nonneg x)).trans_eq (by ring)
  apply energy_op_bound _ p
  intro x
  apply coeff_of_square p
  simpa only [cMass,mul_comm (x _)] using input_row_mass p b x

end
end EulerSum
end SlabHeat3D
