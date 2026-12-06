import SlabHeat3D.Four148Norm
import SlabHeat3D.Four148Shape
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
local notation "Root" => Matrix S S ℝ
local notation "Mat" => Matrix J J ℂ
local notation "O" => Offset n M
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s

local notation "Edge" => S → S → ℂ

theorem shifted148_le (R : J → ℂ) (b : Bool) (d : O) (l : S) {k : ℝ}
    (p : 0≤k) (h : ∀ j,‖R j‖≤k) : ‖shifted148 R b d l‖≤k := by
  by_cases e : ∃ j,offset l j=d
  · obtain ⟨j,rfl⟩ := e
    rw [shifted148_at]
    exact h _
  · push Not at e
    simpa [shifted148,e] using p

theorem shifted148_frame {F : S → J → ℂ} {k : ℝ} (p : 0≤k) (h : ReturnFrame F k)
    (b : Bool) (d : O) : ReturnFrame (fun l i => shifted148 (F i) b d l) k := by
  have toFrame {A : Edge} (z : ‖energyOp A‖≤k) : ReturnFrame A k := by
    intro u
    simpa only [mul_comm (_ : ℂ)] using (energy_op_action A u).trans
      (mul_le_mul_of_nonneg_right z (coeff_nonneg _))
  have t : ReturnFrame (fun i j => F i (component148 b j)) k :=
    toFrame (frame44_column p h (Equiv.refl _) b)
  exact toFrame ((shift_rows_bound d (fun j i => F i (component148 b j))).trans
    (frameOp148 p (return_frame_flip p t)))

/-- Both incidences use a triple entrywise product. For the diagonal
case the third edge is a shifted propagated row. Otherwise it is p(v). -/
theorem tripleFour148 {X Y Z : Edge} {k d : ℝ} (p : 0≤k) (q : 0≤d)
    (x : ReturnFrame X k) (y : ReturnFrame Y k) (z : ReturnFrame Z k)
    (small : (∀ l i,‖X l i‖≤d) ∨ (∀ l i,‖Y l i‖≤d)) :
    ReturnFrame (fun l i => X l i*Y l i*Z l i) (d*(k*k)) := by
  apply row_frame_of_pair (by positivity)
  rcases small with h|h
  · exact return_three_bound q p p h y z
  · simp_rw [mul_comm (X _ _) (Y _ _)]
    exact return_three_bound q p p h x z

def tailEdge148 (V : Root) (A : Mat) (t : ℝ) (v : Fin 4) (j : Fin 6)
    (b : Bool) (d : O) : Edge :=
  fun l i => shifted148 (Matrix.vecMul (legs148 V A t v j i) (complexChart V)) b d l

theorem rightEdge148 (A : Mat) (t : ℝ) (v : Fin 4) (j : Fin 3) (b : Bool) (d : O) :
    tailEdge148 U A t v (last148 j) b d=
      fun l i => shifted148 (native44 U A t (pairedTail v j) i) b d l := by
  fin_cases j <;> rfl

theorem leftEdge148 (A : Mat) (t : ℝ) (v : Fin 4) (j : Fin 6) (h : place148 j=true)
    (b : Bool) (d : O) (l : S) : ‖tailEdge148 U A t v j b d l l‖≤1 := by
  have e : legs148 U A t v j l=fun x => (energyPositionRow U⁻¹ l x:ℂ) := by
    fin_cases j <;> first | rfl | contradiction
  rw [tailEdge148,e,nativeFour148_position p a s]
  exact shifted148_le _ _ _ _ zero_le_one (fun x => by split <;> simp)

end
end SlabHeat3D.EulerSum
