import SlabHeat3D.PeriodicLineSymbol
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
open Matrix
open scoped Matrix MatrixOrder
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "I" => Site n M
local notation "Mat" => Matrix J J ℂ
local notation "RM" => Matrix J J ℝ
local notation "Root" => Matrix I I ℝ
local notation "V" => slabVolume n M
variable {ν : ℝ} (hν : 0<ν)
local notation "B" => barePeriodic ν n M
local notation "ω" => (fun k : SlabGrid n M => bareFrequency ν (gridPoint 0 k))

private theorem column_grid (A : Mat) (v : J → ℂ) (k : SlabGrid n M) (i : Bool) :
    gridPair (A *ᵥ v) k i=∑ b,gridPair (fun a => A a b) k i*v b := by
  simp only [gridPair,gridTransform,mulVec,dotProduct,mul_sum,sum_mul,mul_assoc]
  rw [sum_comm]

include hν in
/-- Exact multiplier of the periodic matrix inside R5 (42). -/
theorem periodic_line_action (u : ℝ) (v : J → ℂ) (k : SlabGrid n M) (i : Bool) :
    gridPair (periodicTwoTime ν u *ᵥ v) k i=
      ∑ j,lineSymbol ν u (gridPoint 0 k) i j*gridPair v k j := by
  have c (b : J) := periodic_real_symbol hν (Pi.single b 1) k u i
  simp only [mulVec_single_one,realGrid] at c
  have r (a b : J) : (((Pi.single b 1 : J → ℝ) a):ℂ)=(1 : Mat) a b := by
    simp [Pi.single_apply,Matrix.one_apply,apply_ite]
  simp_rw [r] at c
  rw [column_grid]
  change (∑ b,gridPair (fun a => (((shortCov B 0 u).col b a):ℂ)) k i*v b)=_
  simp_rw [c,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  simp_rw [mul_assoc,←mul_sum,←column_grid,one_mulVec]

end
end SlabHeat3D
