import SlabHeat3D.ForceExpansion
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory
open scoped Matrix ComplexConjugate
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
universe u v w z

/-- Slab parameters that may vary after the constant in (120). -/
structure Board (ν : ℝ) where
  n : ℕ
  M : ℕ
  [nz : NeZero M]
  ε : ℝ
  pos : 0<ν
  nonneg : 0≤ε
  small : 3*ε<ν^4

attribute [instance] Board.nz

variable {ν : ℝ}

def Board.root (p : Board ν) :=
  hartreeEnergyRoot p.n p.M p.pos zero_le_one p.nonneg p.small

def Board.profile (p : Board ν) :=
  hartreeProfile p.n p.M p.pos zero_le_one p.nonneg p.small

def Board.law (p : Board ν) := gibbs p.n p.M ν 1 p.ε

/-- The shape and bound are fixed over the parameter family. The
actual rows, edges, weights and even their attachments may vary. -/
structure GraphTerm {Ω : Type z} (s : Ω → Board ν) where
  shape : DiagramShape.{u,v}
  bound : ℝ
  input : ∀ o,shape.Input (s o).n (s o).M
  ok : ∀ o,(input o).admissible
  bounded : ∀ o,(input o).Bounded bound

variable {Ω : Type z} {s : Ω → Board ν}
abbrev BoardTest (s : Ω → Board ν) := (o : Ω) → Phase (s o).n (s o).M → ℂ

def GraphTerm.eval (T : GraphTerm s) : BoardTest s := fun o => (T.input o).test (s o).root

/-- A fixed finite list of graph shapes, allowing repetitions.
The list cannot grow with a board parameter or a propagation time. -/
def Expanded (s : Ω → Board ν) (F : BoardTest s) : Prop :=
  ∃ (ι : Type w) (_inst : Fintype ι) (T : ι → GraphTerm.{u,v,z} s),
    ∀ o x,F o x=∑ i,(T i).eval o x

theorem expanded_one (T : GraphTerm.{u,v,z} s) : Expanded.{u,v,0,z} s T.eval :=
  ⟨Unit,inferInstance,fun _ => T,by simp⟩

theorem expanded_zero (s : Ω → Board ν) :
    Expanded.{u,v,0,z} s (fun _ _ => 0) :=
  ⟨Empty,inferInstance,Empty.elim,by simp⟩

theorem Expanded.add {F G : BoardTest s} (a : Expanded.{u,v,0,z} s F)
    (b : Expanded.{u,v,0,z} s G) : Expanded.{u,v,0,z} s (fun o x => F o x+G o x) := by
  obtain ⟨ι,_,T,h⟩ := a
  obtain ⟨κ,_,R,g⟩ := b
  exact ⟨ι ⊕ κ,inferInstance,Sum.elim T R,fun o x => by simp [Fintype.sum_sum_type,h,g]⟩

theorem Expanded.triple {F : BoardTest s} (a : Expanded.{u,v,0,z} s F) :
    Expanded.{u,v,0,z} s (fun o x => 3*F o x) := by
  rw [show (fun o x => 3*F o x)=(fun o x => F o x+F o x+F o x) by funext o x; ring]
  exact (a.add a).add a

theorem expanded_sum {ι : Type w} [Fintype ι] (F : ι → BoardTest s)
    (h : ∀ i,Expanded.{u,v,0,z} s (F i)) :
    Expanded.{u,v,w,z} s (fun o x => ∑ i,F i o x) := by
  choose κ ft T e using h
  letI : ∀ i,Fintype (κ i) := ft
  refine ⟨Σ i,κ i,inferInstance,fun p => T p.1 p.2,fun o x => ?_⟩
  rw [Fintype.sum_sigma]
  exact sum_congr rfl fun i _ => e i o x

end
end SlabHeat3D.EulerSum
