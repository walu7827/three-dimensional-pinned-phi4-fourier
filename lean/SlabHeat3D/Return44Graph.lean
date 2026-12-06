import SlabHeat3D.Return44Rows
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
local notation "Sq" => Matrix J J ℂ
local notation "Quad" => J → J → ℂ
set_option synthInstance.maxSize 8192
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one he hs
local notation "H" => referenceGibbs U

/-- Exactly one contraction after differentiating label v. The
bijection paired_tail_map enumerates the surviving labels at each step. -/
def graph44 (W : Root) (R : Fin 4 → S → J → ℂ) (v : Fin 4) (w : Fin 3) :=
  ((((rowGraph44 R).attachForce v).link w none W).position none).position none

theorem graph44_admissible (W : Root) (R : Fin 4 → S → J → ℂ) (v : Fin 4) (w : Fin 3) :
    (graph44 W R v w).admissible := by
  have a : (rowGraph44 R).admissible := by
    constructor
    · rintro t ⟨⟨⟩,h⟩ _ ⟨⟩
      exact h
    · simp [degree,rowGraph44]
      decide
  have b := (rowGraph44 R).pending_force v a
  have c := ((rowGraph44 R).attachForce v).pending_link w none W (m:=2) b
  apply ((graph44 W R v w).pending_zero none).mp
  exact WickDiagram.pending_position _ _ (WickDiagram.pending_position _ _ c)

theorem graph44_bound {R : Fin 4 → S → J → ℂ} {L : ℝ}
    (b : (rowGraph44 R).Bounded L) (v : Fin 4) (w : Fin 3) :
    (graph44 U R v w).Bounded (linkCost ν L) :=
  ((WickDiagram.Bounded.link hν he hs (b.attachForce v) w none).position none).position none

/-- The column Σ Pqᵀ in (123) uses the harmonic covariance. -/
def contraction44 (W : Root) (r : J → ℂ) (l : S) :=
  (∑ j,r (.inl j)*(siteMoment (referenceGibbs W) false false j l:ℂ))+
    ∑ j,r (.inr j)*(siteMoment (referenceGibbs W) true false j l:ℂ)

/-- R14 (123) in any output chart T. Setting T to the identity
gives the physical tensor. The inverse energy chart is used for time integration. -/
theorem graph44_tensor (R : Fin 4 → S → J → ℂ) (v : Fin 4) (w : Fin 3)
    (T : Sq) (b : Fin 4 → J) :
    ((graph44 U R v w).right T).tensor b=
      ∑ i,∑ l,R v i (.inr l)*contraction44 U (R (pairedTail v w) i) l*
        (T (.inl l) (b 0)*T (.inl l) (b 1)*
          (R (pairedTail v (pairedTail w 0)) i ᵥ* T) (b 2)*
          (R (pairedTail v (pairedTail w 1)) i ᵥ* T) (b 3)) := by
  let e : ((Option Unit → S) ≃ S × (Unit → S)) := Equiv.piOptionEquivProd
  have a (l : S) : (fun j => if j=Sum.inl l then (1:ℂ) else 0) ᵥ* T=T (.inl l) := by
    have d : (fun j => if j=Sum.inl l then (1:ℂ) else 0)=(1 : Sq) (.inl l) := by
      funext j
      simp [Matrix.one_apply,eq_comm]
    rw [d]
    change ((1 : Sq)*T) (.inl l)=_
    rw [one_mul]
  have c (r : J → ℂ) (l : S) :
      (∑ j,r j*(energyLeg 1 j (harmonicVector U (siteLeg l)):ℂ))=contraction44 U r l := by
    rw [Fintype.sum_sum_type,contraction44]
    simp_rw [←covariance_column hν he hs]
    rfl
  rw [WickDiagram.tensor,←Equiv.sum_comp e.symm,Fintype.sum_prod_type]
  simp_rw [←Equiv.sum_comp (Equiv.funUnique Unit S).symm]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun l _ => ?_
  rw [Fintype.prod_option,Fintype.prod_option,Fintype.prod_option,Fin.prod_univ_four]
  simp only [Fintype.prod_unique,Fintype.prod_empty,mul_one]
  change (1*1)*((∑ j,R (pairedTail v w) i j*(energyLeg 1 j (harmonicVector U (siteLeg l)):ℂ)) * R v i (.inr l))*
    ((((fun j => if j=Sum.inl l then (1:ℂ) else 0) ᵥ* T) (b 0))*
     (((fun j => if j=Sum.inl l then (1:ℂ) else 0) ᵥ* T) (b 1))*
     (R (pairedTail v (pairedTail w 0)) i ᵥ* T) (b 2)*
     (R (pairedTail v (pairedTail w 1)) i ᵥ* T) (b 3))=_
  rw [a,c,one_mul,one_mul,mul_comm (contraction44 _ _ _)]

def slots44 (W : Root) (A : Quad) (t : ℝ) (T : Sq) :=
  (3:ℂ) • ∑ v,∑ w,((graph44 W (native44 W A t) v w).right T).tensor

def output44 (W : Root) (A : Quad) (t : ℝ) :=
  energyAppellTensor 1 (referenceGibbs W) (slots44 W A t 1)

theorem slots44_test (W : Root) (A : Quad) (t : ℝ) (T : Sq) (B : Root) :
    energyAppellTensor B (referenceGibbs W) (slots44 W A t T)=
      (3:ℂ) • ∑ v,∑ w,energyAppellTensor B (referenceGibbs W)
        ((graph44 W (native44 W A t) v w).right T).tensor := by
  funext x
  simp only [slots44,energyAppellTensor,sum_apply,Pi.smul_apply,smul_eq_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem output44_graph (W : Root) (A : Quad) (t : ℝ) :
    output44 W A t=(3:ℂ) • ∑ v,∑ w,(graph44 W (native44 W A t) v w).test W := by
  simp only [output44,slots44_test,WickDiagram.right_one,WickDiagram.test]

theorem output44_energy (A : Quad) (t : ℝ) :
    output44 U A t=energyAppellTensor U H (slots44 U A t (complexChart U⁻¹)) := by
  simp only [output44_graph,slots44_test,diagram_inverse_chart hν he hs]

end
end SlabHeat3D.EulerSum
