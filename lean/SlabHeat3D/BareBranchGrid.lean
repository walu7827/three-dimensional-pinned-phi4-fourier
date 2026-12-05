import SlabHeat3D.RayShortReturn
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate Matrix
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open Fin.CommRing
open Matrix
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "Sq" => Matrix J J ℂ

theorem bare_grid_angle_neg (k : ZMod M) : gridAngle (-k)= -gridAngle k := by
  have e : fourier 1 (gridAngle (-k))=fourier 1 (-gridAngle k) := by
    rw [←grid_character]
    have v := grid_character k (-1)
    simpa [fourier_apply] using v
  rw [fourier_one,fourier_one,Subtype.coe_inj] at e
  exact AddCircle.injective_toCircle (by positivity) e

theorem bare_grid_reverse (X : ℝ) (k : SlabGrid n M) :
    gridPoint X (-k)=reverseWave (gridPoint X k) := by
  simp [gridPoint,reverseWave,bare_grid_angle_neg]

theorem bare_char_reverse (k : SlabGrid n M) (x : I) :
    slabChar (-k) x=slabChar k (-x) := by
  simp [slabChar,faceCharacter]

theorem bare_grid_inversion (v : I → ℂ) (x : I) :
    (∑ k : SlabGrid n M,slabChar k (-x)*gridTransform v k)=(slabVolume n M:ℂ)*v x := by
  simp only [gridTransform,mul_sum,←mul_assoc,←slab_char_add]
  rw [sum_comm]
  simp [←sum_mul,slab_char_sum,neg_add_eq_zero,ite_mul]

/-- The inverse Fourier matrix of the two branches in R9 (77).
Sampling a symbol here is a finite-board definition. Passage to the
ray limit uses bounded polynomial approximation. -/
def bareBranchBoard (f : PacketPoint → ℂ) (X : ℝ) : Sq :=
  fun a b => (∑ k : SlabGrid n M,slabChar k (-packetSite a+packetSite b)*
    branchMatrix f (gridPoint X k) (packetMomentum a) (packetMomentum b))/(slabVolume n M:ℂ)

theorem bare_branch_symmetric (f : PacketPoint → ℂ) (X : ℝ) (a b : J) :
    bareBranchBoard f X a b=bareBranchBoard f X b a := by
  unfold bareBranchBoard
  congr 1
  rw [←Equiv.sum_comp (Equiv.neg (SlabGrid n M))]
  apply sum_congr rfl
  intro k _
  change slabChar (-k) _ * branchMatrix f (gridPoint X (-k)) _ _ = _
  rw [bare_char_reverse,bare_grid_reverse,branch_matrix_transpose,
    show -(-packetSite a+packetSite b)= -packetSite b+packetSite a by abel]

end
end SlabHeat3D
