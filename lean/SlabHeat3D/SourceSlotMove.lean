import SlabHeat3D.SourceTraceFrame
import SlabHeat3D.ReversedKernel
import SlabHeat3D.FaceQuadraticInput
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open scoped SchwartzMap FourierTransform Matrix
variable {n M : ℕ} [NeZero M]
local notation "N" => Fin (n+1)
local notation "J" => SlabCoord (Site n M)
local notation "I" => Site n M
local notation "Ph" => Phase n M
local notation "Mat" => Matrix I I ℝ
local notation "Quad" => J → J → ℂ
local notation "TG" => Function.HasTemperateGrowth

/-- Quadratic form of harmonic detailed balance S* = Θ S Θ.
The two port signs from Θ cancel. The signed bath weight remains. -/
theorem source_move_slots (V : Mat) (hv : V.IsSymm) (H : Quad) (t : ℝ) :
    (∑ o : BathPort M,faceSign o*transportedHessian V H t (portLeg n o) (portLeg n o))=
      ∑ i,∑ j,((momentumSign i:ℂ)*(momentumSign j:ℂ)*faceTimeHessian V t i j)*H i j := by
  have e (o : BathPort M) (i : J) :
      energyColumn V t (portLeg n o) i= -(momentumSign i:ℂ)*(fullFaceTrace V t i o:ℂ) := by
    have a := congrArg Complex.ofReal (reversed_kernel V hv t (portLeg n o) i)
    have v : momentumSign (portLeg n o)= -1 := rfl
    rw [v,Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_one] at a
    change (coefficientEntry V t (portLeg n o) i:ℂ)=
      -(momentumSign i:ℂ)*(coefficientEntry V t i (portLeg n o):ℂ)
    linear_combination -a
  simp only [transportedHessian,faceTimeHessian,signed_ports_pair]
  unfold cPair
  simp only [e,mul_sum,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl; intro i _
  rw [sum_comm]
  apply sum_congr rfl; intro j _
  apply sum_congr rfl; intro o _
  unfold faceSign
  ring

end
end SlabHeat3D
