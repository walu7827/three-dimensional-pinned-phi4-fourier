import SlabHeat3D.MeanEstimate
import SlabHeat3D.FourthTotal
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

def mixed151 (W : Root) (ν e t : ℝ) (A : Mat) :=
  pairBoard44 W t (complexChart W⁻¹) (moveRows44 A) (energyPair44 W ν e)

theorem mixed151_add (W : Root) (ν e t : ℝ) (A Y : Mat) :
    rms44 (mixed151 W ν e t (A+Y))≤rms44 (mixed151 W ν e t A)+rms44 (mixed151 W ν e t Y) := by
  have h : moveRows44 (A+Y)=moveRows44 A+moveRows44 Y := rfl
  simp only [mixed151,pairBoard44,h,Matrix.add_mul,Matrix.transpose_add,Matrix.mul_add,
    rms44,Matrix.add_apply]
  exact site44_add _ _

theorem mixed151_smul (W : Root) (ν e t : ℝ) (A : Mat) (c : ℂ) :
    rms44 (mixed151 W ν e t (c • A))=‖c‖*rms44 (mixed151 W ν e t A) := by
  have h : moveRows44 (c • A)=c • moveRows44 A := rfl
  simp only [mixed151,pairBoard44,h,Matrix.smul_mul,Matrix.transpose_smul,Matrix.mul_smul,
    rms44,Matrix.smul_apply,smul_eq_mul,length_mul]
  ring

end
end SlabHeat3D.EulerSum
