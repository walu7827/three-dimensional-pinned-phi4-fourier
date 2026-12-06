import SlabHeat3D.Return44LocalGraph
import SlabHeat3D.Return44Expand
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
local notation "Root" => Matrix S S ℝ
set_option synthInstance.maxSize 8192

open Fin.CommRing
variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
local notation "Family" => Fin 4 → S → J → ℂ
local notation "R₀" => S → J → ℂ

def localShape44 : DiagramShape := ⟨4,Unit,Empty⟩

variable {ι : Type} [Fintype ι]

def localSum44 (t : ι → Pattern44) (r : ℕ) (W : Root) :=
  diagramSum (fun _ : Bool × ι => localShape44)
    (fun j => (t j.2).graph r j.1) W

theorem Pattern44.tensor (d : Pattern44) (r : ℕ) (s : Bool) (b : Fin 4 → J) :
    (d.graph r s).tensor b=signSide44 s*d.kept r (side44 s ∘ b) := by
  rw [WickDiagram.tensor,←Equiv.sum_comp (Equiv.funUnique Unit S).symm,kept,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  by_cases a : interior44 r i <;> simp [graph,atBase,a,mul_assoc]

theorem localSum44_eq (t : ι → Pattern44) (r : ℕ) (W : Root) (R : Family) (Q : R₀)
    (h : ∀ b,physical44 R Q b=3*∑ j,(t j).kept r b) :
    localSum44 t r W=approximation44 W R Q := by
  have e : (∑ j : Bool × ι,((t j.2).graph (n:=n) (M:=M) r j.1).tensor)=
      odd44 (physical44 R Q) := by
    funext b
    have u : (Equiv.refl J) ∘ b=b := rfl
    have v : packetMirror ∘ b=flip44 b := rfl
    simp only [Fintype.sum_prod_type,Fintype.sum_bool,sum_apply,
      Pattern44.tensor,signSide44,side44,Bool.false_eq_true,if_false,if_true,u,v,←mul_sum,
      odd44,Pi.smul_apply,Pi.sub_apply,Function.comp_apply,smul_eq_mul,h]
    ring
  rw [approximation44,←e,sum44_read]
  rfl

def PatternFamily44 (t : ι → Pattern44) (r : ℕ) (K : ℝ) : Prop :=
  (∀ j k,radius44 ((t j).step k)≤r) ∧
  ∀ (n M : ℕ) [NeZero M] (j : ι) (s : Bool),
    let X := (t j).graph (n:=n) (M:=M) r s
    X.admissible ∧ X.Bounded K

theorem patternFamily44_exists (t : ι → Pattern44) : ∃ r K,PatternFamily44 t r K := by
  choose C p h using fun j => (t j).bound
  obtain ⟨K,a⟩ := (Set.finite_range C).bddAbove
  let b := fun j : ι × Fin 4 => radius44 ((t j.1).step j.2)
  refine ⟨univ.sup b,K,fun j k => le_sup (f:=b) (mem_univ (j,k)),?_⟩
  intro n M _ j s
  have d : C j≤K := a ⟨j,rfl⟩
  have g := h j n M (univ.sup b) s
  exact ⟨(t j).ok _ _,(p j).trans d,fun v i => (g.weight v i).trans d,
    fun e => (g.matrix e).trans d,fun c i => (g.column c i).trans d⟩

end
end SlabHeat3D.EulerSum
