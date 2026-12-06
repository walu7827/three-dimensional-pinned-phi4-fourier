import SlabHeat3D.BranchPolynomial
namespace SlabHeat3D
open Finset MeasureTheory Set Filter Fin.CommRing PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate SchwartzMap
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "N" => Fin (n+1)

/-- Exact correction for an integer offset on the cyclic position grid. -/
def rowPhase (p h : ℤ) (n : ℕ) : ℂ :=
  Complex.exp (2*π*Complex.I*((h*p:ℤ):ℂ)/((n:ℂ)+1))

theorem row_phase_limit (p h : ℤ) : Tendsto (rowPhase p h) atTop (𝓝 1) := by
  have a := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℂ)).const_mul
    (2*π*Complex.I*((h*p:ℤ):ℂ))
  simpa only [rowPhase,mul_zero,Complex.exp_zero,←mul_div_assoc,mul_one] using a.cexp

private theorem row_character_grid (p : ℤ) (r : N) :
    fourier p (unitAngle (rowPosition r))=
      ZMod.stdAddChar ((ZMod.finEquiv (n+1) r)*(p:ZMod (n+1))) := by
  rw [grid_character]
  unfold gridAngle rowPosition
  rw [Nat.cast_add,Nat.cast_one]
  rfl

/-- No seam exception. The position character is periodic even though
the normal carrier of a packet need not be on the frequency grid. -/
theorem row_character_shift (p h : ℤ) (r : N) :
    fourier p (unitAngle (rowPosition (r+(h:N))))=
      rowPhase p h n*fourier p (unitAngle (rowPosition r)) := by
  rw [row_character_grid,row_character_grid,map_add,map_intCast,add_mul,
    AddChar.map_add_eq_mul,mul_comm,←Int.cast_mul,ZMod.stdAddChar_apply,
    ZMod.toCircle_intCast,Nat.cast_add,Nat.cast_one]
  rfl

theorem row_character_mirror (p : ℤ) (r : N) :
    fourier p (unitAngle (rowPosition r.rev))=
      rowPhase p (-1) n*fourier p (unitAngle (1-rowPosition r)) := by
  have e : r.rev= -r+((-1:ℤ):N) := by
    have l : (0:N).rev=Fin.last n := by
      apply Fin.ext
      rw [Fin.val_rev,Fin.val_zero,Fin.val_last]
      omega
    have u : Fin.last n= -(1:N) := eq_neg_of_add_eq_zero_left (Fin.last_add_one n)
    have v := Fin.rev_add (0:N) r
    rw [zero_add,l,u] at v
    rw [v,Int.cast_neg,Int.cast_one]
    abel
  rw [e,row_character_shift,unit_angle_reverse]
  congr 1
  have z := row_character_grid (-p) r
  rw [fourier_apply,neg_smul,←smul_neg,←fourier_apply,Int.cast_neg,mul_neg] at z
  rw [row_character_grid,map_neg,neg_mul,z]

end
end SlabHeat3D
