import SlabHeat3D.ShortInputRows
import SlabHeat3D.ShortContinuity
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open scoped Matrix Interval
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "I" => Site n M
local notation "Quad" => J → J → ℂ
local notation "V" => slabVolume n M
local notation "Sq" => Matrix J J ℂ

theorem short_row_mul {A B C D : Sq} {K L e f : ℝ}
    (a : RowHSApprox V A B K e) (b : RowHSApprox V C D L f) :
    RowHSApprox V (A*C) (B*D) (K*L) (L*e+K*f) :=
  row_approx_join a (row_approx_flip b)

theorem short_position_rows {A B : Sq} {K e : ℝ} (a : RowHSApprox V A B K e) :
    RowHSApprox V (fun i : I => A (.inl i)) (fun i : I => B (.inl i)) K e := by
  let P := fun i : I => (Pi.single (.inl i) 1 : J → ℂ)
  have p : ReturnFrame P 1 := by
    intro z
    have eq (i : I) : (∑ j,z j*P i j)=z (.inl i) := by simp [P,Pi.single_apply,mul_ite]
    simp_rw [eq,one_mul]
    apply Real.sqrt_le_sqrt
    unfold cMass
    rw [Fintype.sum_sum_type]
    exact le_add_of_nonneg_right (sum_nonneg fun i _ => sq_nonneg ‖z (.inr i)‖)
  have q := row_approx_join (row_approx_same V zero_le_one p) (row_approx_flip a)
  have eq (C : Sq) : rowJoin P (fun j i => C i j)=fun i : I => C (.inl i) := by
    funext i j
    simp [P,rowJoin,Pi.single_apply,ite_mul]
  rw [eq,eq,mul_zero,one_mul,one_mul,zero_add] at q
  exact q

/-- In energy coordinates, X(t)D reads the propagated native rows.
Its position rows at t and zero give P and R. Multiplication on the
left by AD gives the propagated input rows in the momentum block. -/
def shortBoard (D : Sq) (X : ℝ → Sq) (A : Sq) (t : ℝ) : Quad :=
  returnProducts (fun i => (X t*D) (.inl i)) (fun i => (X 0*D) (.inl i))
    (fun i => (A*(D*(X t*D))) (.inr i))

def periodicOutput (ν : ℝ) (A : Sq) :=
  shortBoard (complexChart (bareRoot ν n M)) (periodicTwoTime ν) A

theorem periodic_output_cont (ν : ℝ) (A : Sq) (i j : J) :
    Continuous (fun t => periodicOutput ν A t i j) := by
  have c (a b : J) : Continuous (fun t => periodicTwoTime (n:=n) (M:=M) ν t a b) :=
    short_cov_continuous _ _ _ _
  simp only [periodicOutput,shortBoard,returnProducts,returnSymmetric,returnSandwich,
    cPair,returnLink,returnMomentum,Matrix.mul_apply]
  fun_prop

end
end SlabHeat3D
