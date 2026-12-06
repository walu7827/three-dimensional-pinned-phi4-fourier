import SlabHeat3D.PositionSourceBound
import SlabHeat3D.ReturnSeparation
import SlabHeat3D.FourthTensor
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

/-- R14 (122), with vertex 0 labelled i and vertex 1 labelled l.
The edge takes the momentum column of the same row as the last leg. -/
def graph42 (D : S → ℂ) (A : Sq) : WickDiagram n M (Fin 4) (Fin 2) (Fin 1) where
  a := fun _ => 0
  d := fun _ => 1
  r := fun j => if j=3 then 0 else 1
  weight := fun v i => if v=0 then 6*D i else 1
  matrix := fun _ i l => A (.inl i) (.inr l)
  row := fun j i => if j=3 then A (.inl i) else (1 : Sq) (.inl i)

theorem graph42_legs (D : S → ℂ) (A : Sq) :
    WickDiagram.threePositions (k:=1) (graph42 D A) 1 := by
  exact ⟨⟨rfl,rfl,rfl⟩,fun _ => ⟨rfl,rfl,rfl⟩⟩

theorem graph42_admissible (D : S → ℂ) (A : Sq) : (graph42 D A).admissible := by
  constructor
  · rintro t ⟨i,hi⟩ h j
    have a : (0 : Fin 2) ∈ t ↔ 1 ∈ t := h 0
    fin_cases i <;> fin_cases j <;> first | exact hi | exact a.mp hi | exact a.mpr hi
  · change ∀ v : Fin 2,Even (degree (fun _ : Fin 1 => 0) (fun _ => 1) univ v+
      ∑ j : Fin 4,if (if j=3 then (0 : Fin 2) else 1)=v then 1 else 0)
    decide

/-- The two vertex sums keep all four labelled slots in the given order. -/
theorem graph42_tensor (D : S → ℂ) (A T : Sq) (b : Fin 4 → J) :
    ((graph42 D A).right T).tensor b=
      ∑ i,∑ l,6*D i*A (.inl i) (.inr l)*
        (T (.inl l) (b 0)*T (.inl l) (b 1)*T (.inl l) (b 2)*(A*T) (.inl i) (b 3)) := by
  have e (l : S) (j : J) : ((1 : Sq) (.inl l) ᵥ* T) j=T (.inl l) j := by
    change ((1 : Sq)*T) (.inl l) j=_
    rw [one_mul]
  rw [WickDiagram.tensor,←Equiv.sum_comp (finTwoArrowEquiv S).symm,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => sum_congr rfl fun l _ => ?_
  rw [Fin.prod_univ_two,Fin.prod_univ_one,Fin.prod_univ_four]
  change (6*D i*1*A (.inl i) (.inr l))*
    (((1 : Sq) (.inl l) ᵥ* T) (b 0)*((1 : Sq) (.inl l) ᵥ* T) (b 1)*
      ((1 : Sq) (.inl l) ᵥ* T) (b 2)*(A*T) (.inl i) (b 3))=_
  simp only [e,mul_one]

end
end SlabHeat3D.EulerSum
