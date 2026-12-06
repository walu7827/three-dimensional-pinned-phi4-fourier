import SlabHeat3D.Inner148Middle
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Mat" => Matrix J J ℂ
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
open Matrix

/-- Only the last of the original four labels carries the input Hessian. -/
def reads152 (j : Fin 4) (f : Mat → ℂ) : Prop :=
  (j=3 → ∀ (A D : Mat) (c d : ℂ),f (c • A+d • D)=c*f A+d*f D) ∧
  (j≠3 → ∀ A,f A=f 0)

theorem native152_reads (t : ℝ) (j : Fin 4) (i : S) (b : J) :
    reads152 j (fun A => native44 U A t j i b) := by
  constructor
  · intro h A D c d
    simp only [native44_rows p a s,h,if_true]
    change (((c • A (.inr i)+d • D (.inr i)) ᵥ* complexChart U) ᵥ* physicalEvolution U t) b=_
    simp only [add_vecMul,smul_vecMul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  · intro h A
    simp only [native44_rows p a s,if_neg h]

theorem joined152_reads (t : ℝ) (j : Fin 4) (i l : S) :
    reads152 j (fun A => rowJoin (native44 U A t j) (cov44 U) i l) := by
  constructor
  · intro h A D c d
    simp only [rowJoin,mul_sum,←sum_add_distrib]
    refine sum_congr rfl fun b _ => ?_
    have e := (native152_reads p a s t j i b).1 h A D c d
    dsimp only at e
    rw [e]
    ring
  · intro h A
    exact sum_congr rfl fun b _ => congrArg (· * cov44 U l b) ((native152_reads p a s t j i b).2 h A)

def once152 (v w y z : Fin 4) : Prop :=
  (v=3 ∧ w≠3 ∧ y≠3 ∧ z≠3) ∨ (v≠3 ∧ w=3 ∧ y≠3 ∧ z≠3) ∨
  (v≠3 ∧ w≠3 ∧ y=3 ∧ z≠3) ∨ (v≠3 ∧ w≠3 ∧ y≠3 ∧ z=3)

theorem labels152_once (j : Fin 4 × Fin 3) :
    once152 j.1 (pairedTail j.1 j.2) (pairedTail j.1 (pairedTail j.2 0))
      (pairedTail j.1 (pairedTail j.2 1)) := by
  unfold once152
  revert j
  decide

omit [NeZero M] in
theorem product152_mix {v w y z : Fin 4} (h : once152 v w y z)
    {f g r u : Mat → ℂ} (hf : reads152 v f) (hg : reads152 w g)
    (hr : reads152 y r) (hu : reads152 z u) (k c d : ℂ) (A D : Mat) :
    let X := c • A+d • D
    f X*k*g X*(r X*u X)=c*(f A*k*g A*(r A*u A))+d*(f D*k*g D*(r D*u D)) := by
  dsimp only
  rcases h with ⟨i,j,l,m⟩|⟨i,j,l,m⟩|⟨i,j,l,m⟩|⟨i,j,l,m⟩
  · simp only [hf.1 i,hg.2 j,hr.2 l,hu.2 m]; ring
  · simp only [hf.2 i,hg.1 j,hr.2 l,hu.2 m]; ring
  · simp only [hf.2 i,hg.2 j,hr.1 l,hu.2 m]; ring
  · simp only [hf.2 i,hg.2 j,hr.2 l,hu.1 m]; ring

end
end SlabHeat3D.EulerSum
