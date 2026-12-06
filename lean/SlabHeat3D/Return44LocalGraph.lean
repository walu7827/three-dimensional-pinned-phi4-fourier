import SlabHeat3D.Return44Offsets
import SlabHeat3D.Return44Seam
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter
open scoped Matrix ComplexConjugate Topology Interval
open PacketTopology ProbabilityTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {n M k : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "J" => SlabCoord (Site n M)
set_option synthInstance.maxSize 8192

open Fin.CommRing
variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]

theorem leg44_frame (d : RelativeStep) (c : Bool) :
    ReturnFrame (leg44 (n:=n) (M:=M) d c) 1 := by
  intro z
  simp only [leg44,mul_ite,mul_one,mul_zero,sum_ite_eq,Finset.mem_univ,if_true,one_mul]
  apply Real.sqrt_le_sqrt
  unfold cMass
  refine le_trans (Equiv.sum_comp (Equiv.addRight (wrapStep n M d))
    (fun i => ‖z (energyIndex c i)‖^2)).le ?_
  rw [Fintype.sum_sum_type]
  cases c
  · exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)
  · exact le_add_of_nonneg_left (sum_nonneg fun _ _ => sq_nonneg _)

def side44 (s : Bool) : J ≃ J := if s then packetMirror else Equiv.refl _
def signSide44 (s : Bool) : ℂ := if s then -(3/2) else 3/2

/-- One common summation vertex. Its weight retains the two contracted
edges. Reflection acts on all four columns together. -/
def Pattern44.graph (d : Pattern44) (r : ℕ) (s : Bool) :
    WickDiagram n M (Fin 4) Unit Empty where
  a := Empty.elim
  d := Empty.elim
  r := fun _ => ()
  matrix := Empty.elim
  weight := fun _ i => if interior44 r i then signSide44 s*d.weight i else 0
  row := fun j i b => leg44 (d.step j) (d.component j) i (side44 s b)

theorem Pattern44.ok (d : Pattern44) (r : ℕ) (s : Bool) :
    (d.graph (n:=n) (M:=M) r s).admissible := by
  constructor
  · rintro t ⟨⟨⟩,h⟩ _ ⟨⟩
    exact h
  · simp [degree,graph]
    decide

theorem Pattern44.actual (d : Pattern44) {r : ℕ} (a : ∀ j,radius44 (d.step j)≤r)
    (s : Bool) (i : S) (h : (d.graph r s).weight () i≠0) (j : Fin 4) :
    lift44 (i+wrapStep n M (d.step j))=lift44 i+d.step j := by
  apply interior44_shift _ (a j)
  by_contra e
  exact h (if_neg e)

theorem amp44_bound (t : RowTerm) :
    ∃ C : ℝ,0≤C ∧ ∀ (n M : ℕ) [NeZero M] (i : Site n M),‖amp44 t i‖≤C := by
  obtain ⟨C,h⟩ := t.tends.norm.bddAbove_range
  have a (n) : ‖t.weight n‖≤C := h ⟨n,rfl⟩
  refine ⟨C,(norm_nonneg _).trans (a 0),?_⟩
  intro n M _ i
  rw [amp44,norm_mul,wave_unit,mul_one]
  exact a n

theorem Pattern44.bound (d : Pattern44) :
    ∃ C : ℝ,1≤C ∧ ∀ (n M : ℕ) [NeZero M] (r : ℕ) (s : Bool),
      (d.graph (n:=n) (M:=M) r s).Bounded C := by
  obtain ⟨A,p,a⟩ := amp44_bound d.edge
  obtain ⟨B,u,b⟩ := amp44_bound d.y.2
  obtain ⟨D,v,e⟩ := amp44_bound d.z.2
  refine ⟨max 1 (3/2*(A*B*D)),le_max_left _ _,?_⟩
  intro n M _ r s
  refine ⟨le_max_left _ _,?_,(fun i => nomatch i),?_⟩
  · intro _ i
    change ‖if interior44 r i then signSide44 s*d.weight i else 0‖≤_
    split
    · rw [weight,norm_mul,norm_mul,norm_mul]
      have l : ‖signSide44 s‖≤3/2 := by cases s <;> norm_num [signSide44]
      exact (mul_le_mul l (mul_le_mul (mul_le_mul (a n M i) (b n M i) (norm_nonneg _) p)
        (e n M i) (norm_nonneg _) (mul_nonneg p u)) (by positivity) (by norm_num)).trans
          (le_max_right _ _)
    · rw [norm_zero]
      exact zero_le_one.trans (le_max_left _ _)
  · intro c j
    exact (frame44_column zero_le_one (leg44_frame (d.step j) (d.component j))
      (side44 s) (c j)).trans (le_max_left _ _)

end
end SlabHeat3D.EulerSum
