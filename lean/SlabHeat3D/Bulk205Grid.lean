import SlabHeat3D.Bulk205Board
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

variable {n M k : ℕ} [NeZero M] {ν : ℝ} (p : 0<ν)
local notation "I" => Site n M
local notation "Mat" => Matrix I I ℝ
local notation "V" => bareRoot ν n M

/-- Finite normalized Fourier coefficient of the position link. -/
def link205 (ν t : ℝ) := shiftLink (barePositionSide ν 0) (barePositionSide ν t)

def gridCube205 (ν t : ℝ) (k : SlabGrid n M) :=
  ∑ z : I,slabChar k (-z)*bareGridLine 0 (link205 ν t) z ^ 3

def cube205 (ν t : ℝ) : Mat :=
  let A := line205 (bareRoot ν n M)⁻¹ (bareRotation ν t)ᵀ
  A ⊙ A ⊙ A

include p in
theorem grid_line205 (t : ℝ) (i j : I) :
    (line205 V⁻¹ (bareRotation ν t)ᵀ i j : ℂ)=bareGridLine 0 (link205 ν t) (-i+j) := by
  have e := bare_action_link (bare_action_position (n:=n) (M:=M) p 0 0)
    (bare_action_position p 0 t) false false i j
  rw [←bare_zero_side_row p,←bare_position_side_row p] at e
  have w (x : I) : siteReadingRow V⁻¹ false x=energyTestRow V (siteTestRow x) := by
    funext y
    exact (bare_position_entry x y).symm
  refine Eq.trans ?_ e
  unfold line205
  rw [Matrix.mul_assoc,Matrix.mul_apply,Complex.ofReal_sum]
  apply sum_congr rfl
  intro k _
  rw [Matrix.mul_apply,Complex.ofReal_mul,w]
  simp only [transpose_apply,w]
  rfl

private theorem diagonal_sum205 (g v : I → ℂ) (k : SlabGrid n M) :
    gridTransform (fun x => ∑ y,g (-x+y)*v y) k=
      (∑ z,slabChar k (-z)*g z)*gridTransform v k := by
  unfold gridTransform
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  rw [sum_mul,←Equiv.sum_comp ((Equiv.neg I).trans (Equiv.addRight y))
    (fun z => slabChar k (-z)*g z*(slabChar k y*v y))]
  apply sum_congr rfl
  intro x _
  change slabChar k x*(g (-x+y)*v y)=slabChar k (-(-x+y))*g (-x+y)*(slabChar k y*v y)
  rw [show slabChar k x=slabChar k (-(-x+y))*slabChar k y by rw [←slab_char_add]; congr 1; abel]
  ring

include p in
theorem grid_cube205 (t : ℝ) (v : I → ℂ) (k : SlabGrid n M) :
    gridTransform (complexStiffness (cube205 ν t) *ᵥ v) k=
      gridCube205 ν t k*gridTransform v k := by
  have e (x y : I) : complexStiffness (cube205 ν t) x y=
      bareGridLine 0 (link205 ν t) (-x+y)^3 := by
    rw [←grid_line205 p]
    simp [complexStiffness,cube205,hadamard_apply,pow_succ]
  change gridTransform (fun x => ∑ y,complexStiffness (cube205 ν t) x y*v y) k=_
  simp only [e]
  exact diagonal_sum205 (fun z => bareGridLine 0 (link205 ν t) z^3) v k

end
end SlabHeat3D.EulerSum
