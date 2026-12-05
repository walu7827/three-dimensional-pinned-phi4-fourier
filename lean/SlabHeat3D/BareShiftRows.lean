import SlabHeat3D.BareFixedPosition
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

theorem bare_spatial_shift (P : SpatialPolynomial) : SameShift (n:=n) (M:=M) P.matrix := by
  intro i j x y z
  unfold SpatialPolynomial.matrix slabQuantize
  apply sum_congr rfl
  intro a _
  simp only [modeMatrix,index_eq_iff,(energy_index_read _ _).1,(energy_index_read _ _).2,
    P.fixed a,add_right_comm x z,add_left_inj]

private def RowShift (P : I → J → ℂ) :=
  ∀ i (x y z : I),P (x+z) (energyIndex i (y+z))=P x (energyIndex i y)

private theorem link_shift {P R : I → J → ℂ} (p : RowShift P) (r : RowShift R)
    (x y z : I) : returnLink P R (x+z) (y+z)=returnLink P R x y := by
  rw [returnLink,returnLink,energy_index_sum,energy_index_sum]
  apply sum_congr rfl
  intro i _
  rw [←Equiv.sum_comp (Equiv.addRight z)]
  exact sum_congr rfl fun a _ => congrArg₂ (· * ·) (p i x a z) (r i y a z)

private theorem symmetric_shift {H : I → I → ℂ} {P R : I → J → ℂ}
    (h : ∀ x y z,H (x+z) (y+z)=H x y) (p : RowShift P) (r : RowShift R) :
    SameShift (returnSymmetric H P R) := by
  have a (i j : Bool) (x y z : I) :
      returnSandwich H P R (energyIndex i (x+z)) (energyIndex j (y+z))=
        returnSandwich H P R (energyIndex i x) (energyIndex j y) := by
    unfold returnSandwich cPair
    rw [←Equiv.sum_comp (Equiv.addRight z)]
    apply sum_congr rfl
    intro u _
    rw [←Equiv.sum_comp (Equiv.addRight z)]
    apply sum_congr rfl
    intro v _
    exact congrArg₂ (· * ·) (congrArg₂ (· * ·) (p i u x z) (h u v z)) (r j v y z)
  exact fun i j x y z => congrArg₂ (· + ·) (a i j x y z) (a j i y x z)

private theorem products_shift {P R Y : I → J → ℂ}
    (p : RowShift P) (r : RowShift R) (y : RowShift Y) :
    SameShift (returnProducts P R Y) := by
  have a (x l z : I) : returnMomentum P (x+z) (l+z)=returnMomentum P x l := p true x l z
  have b (x l z : I) : returnMomentum Y (x+z) (l+z)=returnMomentum Y x l := y true x l z
  have u := symmetric_shift (H:=fun i l => returnLink P R i l*returnMomentum P i l*returnLink P R i l)
    (by intros; simp only [link_shift p r,a]) y r
  have v := symmetric_shift (H:=fun i l => returnLink P R i l*returnMomentum P i l*returnLink Y R i l)
    (by intros; simp only [link_shift p r,a,link_shift y r]) p r
  have w := symmetric_shift (H:=fun i l => returnLink P R i l*returnMomentum Y i l*returnLink P R i l)
    (by intros; simp only [link_shift p r,b]) p r
  intro i j x l z
  simp only [returnProducts,u i j x l z,v i j x l z,w i j x l z]

theorem bare_output_shift (D X Z : SpatialPolynomial) {A : Sq} (a : SameShift A) :
    SameShift (shiftOutput D X Z A) := by
  have d := bare_spatial_shift (n:=n) (M:=M) D
  have p := same_shift_mul (bare_spatial_shift X) d
  have r := same_shift_mul (bare_spatial_shift Z) d
  have y := same_shift_mul a (same_shift_mul d p)
  exact products_shift (p false) (r false) (y true)

end
end SlabHeat3D
