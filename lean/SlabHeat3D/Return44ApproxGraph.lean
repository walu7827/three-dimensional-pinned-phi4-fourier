import SlabHeat3D.Return44Matrix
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

local notation "R₀" => S → J → ℂ
local notation "Family" => Fin 4 → S → J → ℂ

/-- Both edges keep the same two site indices when the covariance
column is replaced. Reflection acts only on open physical columns. -/
def approxGraph44 (R : Family) (Q : R₀) (v : Fin 4) (w : Fin 3) (z : ℂ)
    (σ : J ≃ J) : WickDiagram n M (Fin 4) (Fin 2) (Fin 2) where
  a := fun _ => 0
  d := fun _ => 1
  r := ![1,1,0,0]
  weight := fun j _ => if j=0 then z else 1
  matrix := ![returnMomentum (R v),rowJoin (R (pairedTail v w)) Q]
  row := fun j i b => ![pos44,pos44,R (pairedTail v (pairedTail w 0)),
    R (pairedTail v (pairedTail w 1))] j i (σ b)

theorem approx44_tensor (R : Family) (Q : R₀) (v : Fin 4) (w : Fin 3) (z : ℂ)
    (σ : J ≃ J) (b : Fin 4 → J) :
    (approxGraph44 R Q v w z σ).tensor b=z*term44 R Q v w (σ ∘ b) := by
  rw [WickDiagram.tensor,←Equiv.sum_comp (finTwoArrowEquiv S).symm,Fintype.sum_prod_type,
    term44,block44_entry,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [Fin.prod_univ_two,Fin.prod_univ_two,Fin.prod_univ_four,edge44]
  change z*1*(returnMomentum (R v) i l*rowJoin (R (pairedTail v w)) Q i l)*
    (pos44 l (σ (b 0))*pos44 l (σ (b 1))*R (pairedTail v (pairedTail w 0)) i (σ (b 2))*
      R (pairedTail v (pairedTail w 1)) i (σ (b 3)))=_
  simp only [Function.comp_apply,mul_one,mul_assoc]

theorem approx44_ok (R : Family) (Q : R₀) (v : Fin 4) (w : Fin 3) (z : ℂ)
    (σ : J ≃ J) : (approxGraph44 R Q v w z σ).admissible := by
  constructor
  · rintro t ⟨i,hi⟩ h j
    have a : (0 : Fin 2) ∈ t ↔ 1 ∈ t := h 0
    fin_cases i <;> fin_cases j <;> first | exact hi | exact a.mp hi | exact a.mpr hi
  · change ∀ i : Fin 2,Even (degree (fun _ : Fin 2 => 0) (fun _ => 1) univ i+
      ∑ j : Fin 4,if (![1,1,0,0] : Fin 4 → Fin 2) j=i then 1 else 0)
    decide

theorem frame44_column {A : R₀} {K : ℝ} (k : 0≤K) (a : ReturnFrame A K)
    (σ : J ≃ J) (t : Bool) :
    ‖energyOp (fun i j => A i (σ (if t then Sum.inr j else Sum.inl j)))‖≤K := by
  have b : ReturnFrame (fun i j => A i (σ j)) K := by
    intro z
    have h := a (z ∘ σ.symm)
    have e : cLength (z ∘ σ.symm)=cLength z := by
      exact congrArg Real.sqrt (σ.symm.sum_comp (fun j => ‖z j‖^2))
    rw [e] at h
    have d (i) := σ.sum_comp (fun j => (z ∘ σ.symm) j*A i j)
    simp only [Function.comp_apply,Equiv.symm_apply_apply] at d
    simp_rw [d]
    exact h
  apply energy_op_bound _ k
  intro x
  let y : J → ℂ := if t then Sum.elim 0 x else Sum.elim x 0
  have h := b y
  have e : cLength y=cLength x := by
    unfold cLength cMass
    rw [Fintype.sum_sum_type]
    cases t <;> simp [y]
  rw [e] at h
  cases t <;> simpa [Fintype.sum_sum_type,y,mul_comm] using h

def approx44Cost (K : ℝ) := max 3 (max K (K*K))

theorem approx44_bound {R : Family} {Q : R₀} {K : ℝ} (k : 0≤K)
    (r : ∀ j,ReturnFrame (R j) K) (c : ReturnFrame Q K)
    (v : Fin 4) (w : Fin 3) {z : ℂ} (hz : ‖z‖≤3) (σ : J ≃ J) :
    (approxGraph44 R Q v w z σ).Bounded (approx44Cost K) := by
  have m : 3≤approx44Cost K := le_max_left _ _
  have l : 1≤approx44Cost K := le_trans (by norm_num : (1:ℝ)≤3) m
  have d : K≤approx44Cost K := (le_max_left _ _).trans (le_max_right _ _)
  refine ⟨l,?_,?_,?_⟩
  · intro j i
    change ‖if j=0 then z else 1‖≤_
    split
    · exact hz.trans m
    · rwa [norm_one]
  · intro j
    fin_cases j
    · exact (frame44_column k (r v) (Equiv.refl _) true).trans d
    · apply le_trans _ (show K*K≤approx44Cost K from (le_max_right _ _).trans (le_max_right _ _))
      apply energy_op_bound _ (mul_nonneg k k)
      intro x
      change cLength (fun i => ∑ j,rowJoin (R (pairedTail v w)) Q i j*x j)≤_
      simpa only [rowJoin,mul_comm] using return_frame_join k k (r (pairedTail v w)) c x
  · intro b j
    have a := fun t => (frame44_column zero_le_one (pos44_frame (n:=n) (M:=M)) σ t).trans l
    have h := fun i t => (frame44_column k (r i) σ t).trans d
    fin_cases j
    · exact a (b 0)
    · exact a (b 1)
    · exact h (pairedTail v (pairedTail w 0)) (b 2)
    · exact h (pairedTail v (pairedTail w 1)) (b 3)

end
end SlabHeat3D.EulerSum
