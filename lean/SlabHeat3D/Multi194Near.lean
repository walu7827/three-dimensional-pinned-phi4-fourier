import SlabHeat3D.Multi194Taylor
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Filter
open scoped Matrix Topology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
variable {h R : ℝ}

variable {l d : ℕ}
local notation "X" => ComplexSlots J l

open Fin.CommRing

def coord194 (b : Bool) (x : I) : J := if b then .inr x else .inl x

def trace194 (e : MarkLayout l d) (u : RelativeStep) (b c : Bool) (K : X)
    (z : (Fin d → J) × I) :=
  K (putMarks e ![coord194 b z.2,coord194 c (shift192 n M u z.2)] z.1)

def near194 (e : MarkLayout l d) (r : ℕ) (K : X) (y : Fin l → J) :=
  if slabSteps (componentSite (y (e (.inl 0)))) (componentSite (y (e (.inl 1))))<r
    then K y else 0

def count194 (r : ℕ) := Fintype.card (↥(box192 r) × Bool × Bool)

/-- Cover the near part by true coordinate readings at a finite set
of shifts. Wrapping the normal coordinate only enlarges this bound. -/
theorem near_mass194 (e : MarkLayout l d) (r : ℕ) (K : X) {C : ℝ}
    (read : ∀ u b c,cMass (trace194 e u b c K)≤C) :
    cMass (near194 e r K)≤count194 r*C := by
  classical
  let P := fun y : Fin l → J =>
    slabSteps (componentSite (y (e (.inl 0)))) (componentSite (y (e (.inl 1))))<r
  let Z := ↥(box192 r) × Bool × Bool
  let f := fun t : Z × ((Fin d → J) × I) =>
    putMarks e ![coord194 t.1.2.1 t.2.2,coord194 t.1.2.2 (shift192 n M t.1.1 t.2.2)] t.2.1
  have sub : univ.filter P ⊆ univ.image f := by
    intro y hy
    let x := y (e (.inl 0))
    let z := y (e (.inl 1))
    obtain ⟨u,hu,h⟩ := cover192 (le_of_lt (show slabSteps (componentSite x)
      (componentSite z)<r from (mem_filter.mp hy).2))
    refine mem_image.mpr ⟨((⟨u,hu⟩,x.isRight,z.isRight),
      (fun j => y (e (.inr j)),componentSite x)),mem_univ _,?_⟩
    have recov (w : J) : coord194 w.isRight (componentSite w)=w := by cases w <;> rfl
    funext i
    obtain ⟨j,rfl⟩ := e.surjective i
    cases j with
    | inr j => simp [f,putMarks]
    | inl j =>
      fin_cases j
      · simpa [f,putMarks] using recov x
      · simpa [f,putMarks,h] using recov z
  have eq : cMass (near194 e r K)=∑ y ∈ univ.filter P,‖K y‖^2 := by
    rw [cMass,sum_filter]
    refine sum_congr rfl fun y _ => ?_
    change ‖if P y then K y else 0‖^2=if P y then ‖K y‖^2 else 0
    split <;> simp
  rw [eq]
  refine (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => sq_nonneg _)).trans
    ((sum_image_le_of_nonneg (fun _ _ => sq_nonneg _)).trans ?_)
  rw [Fintype.sum_prod_type,←nsmul_eq_mul]
  exact sum_le_card_nsmul _ _ _ (fun t _ => read t.1 t.2.1 t.2.2)

end
end SlabHeat3D.EulerSum
