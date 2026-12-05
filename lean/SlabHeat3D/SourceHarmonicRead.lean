import SlabHeat3D.SourceSlotMove
import SlabHeat3D.SourceGibbsRead
import SlabHeat3D.HarmonicQuadraticInput
import SlabHeat3D.ReversedEndpoints
import SlabHeat3D.PacketMirrorTest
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

/-- [P_t^H Q, σ] in the R8 bilinear convention, with harmonic evolution
and the original interacting Gibbs preparation. -/
def harmonicSourcePair (ν ε : ℝ) (V : Mat) (Q : Ph → ℂ) (t : ℝ) :=
  ((1/slabVolume n M):ℝ) •
    (∫ x,harmonicTransition V t Q x*(sigma (momentumReverse x).2:ℂ) ∂gibbs n M ν 1 ε)

variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "unitSpring" => (by norm_num : (0:ℝ)≤1)
local notation "W" => hartreeEnergyRoot n M hν unitSpring he hs
local notation "G" => gibbs n M ν 1 ε

/-- First read the momentum diagonal in the true Gibbs law. Then move
the two harmonic legs using the exact energy-coordinate adjoint. -/
theorem harmonic_source_read (H : Quad) {t : ℝ} (ht : 0≤t) :
    Integrable (fun x => harmonicTransition W t (fun y => wickTwo H (energyChart W y)) x*
      (sigma (momentumReverse x).2:ℂ)) G ∧
    harmonicSourcePair ν ε W (fun y => wickTwo H (energyChart W y)) t=
      reversedQuadraticTrace (faceTimeHessian W t) H := by
  have hv : (W).IsSymm := by
    simpa only [Matrix.IsSymm,Matrix.conjTranspose_eq_transpose_of_trivial] using
      (physical_energy_root_posDef (n:=n) (M:=M) hν unitSpring he hs).isHermitian.eq
  have a := source_gibbs_read hν he W (transportedHessian W H t)
  unfold harmonicSourcePair
  simp_rw [harmonic_two_transition hν unitSpring he hs ht,reversed_source_even,
    mul_comm (wickTwo _ _)]
  refine ⟨a.1,?_⟩
  rw [a.2,source_move_slots W hv,reversedQuadraticTrace,←mul_smul_comm]

end
end SlabHeat3D
