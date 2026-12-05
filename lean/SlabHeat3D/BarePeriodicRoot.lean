import SlabHeat3D.PeriodicHartreeGeometry
import SlabHeat3D.SlabGridEnergy
import SlabHeat3D.FlightReflectivity
import SlabHeat3D.PacketSquareRoot
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
open Matrix
open scoped Matrix MatrixOrder
variable {n : ℕ}
local notation "N" => Fin (n+1)
variable {M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "I" => Site n M
local notation "oneSpring" => (by norm_num : (0:ℝ)≤1)
def barePeriodic (ν : ℝ) (n M : ℕ) [NeZero M] :=
  torusHartree ν 1 0 (0 : Field n M)

def bareRoot (ν : ℝ) (n M : ℕ) [NeZero M] := CFC.sqrt (barePeriodic ν n M)

variable {ν : ℝ}

theorem bare_periodic_positive (hν : 0<ν) : (barePeriodic ν n M).PosDef :=
  torus_hartree_posDef hν oneSpring le_rfl (fun _ => le_rfl)

private theorem positive_root {B : Matrix I I ℝ} (h : B.PosDef) : (CFC.sqrt B).PosDef :=
  h.isStrictlyPositive.sqrt.posDef

theorem bare_root_positive (hν : 0<ν) : (bareRoot ν n M).PosDef :=
  positive_root (bare_periodic_positive hν)

theorem bare_root_square (hν : 0<ν) :
    bareRoot ν n M*bareRoot ν n M=barePeriodic ν n M := by
  rw [←sq]
  exact CFC.sq_sqrt _ (bare_periodic_positive hν).posSemidef.nonneg

/-- Bare dispersion in the angle convention already used by (45). -/
def bareFrequency (ν : ℝ) (x : PacketPoint) :=
  Real.sqrt (limitingNormalMass ν x.2.2.1 x.2.2.2+2-2*(fourier 1 x.2.1).re)

private theorem bare_radicand (hν : 0<ν) (x : PacketPoint) :
    0<limitingNormalMass ν x.2.2.1 x.2.2.2+2-2*(fourier 1 x.2.1).re := by
  have h (a : WaveCircle) : (fourier 1 a).re≤1 :=
    (Complex.re_le_norm _).trans_eq (Circle.norm_coe _)
  unfold limitingNormalMass
  linarith only [sq_pos_of_pos hν,h x.2.1,h x.2.2.1,h x.2.2.2]

theorem bare_frequency_pos (hν : 0<ν) (x : PacketPoint) : 0<bareFrequency ν x :=
  Real.sqrt_pos_of_pos (bare_radicand hν x)

theorem bare_frequency_square (hν : 0<ν) (x : PacketPoint) :
    bareFrequency ν x^2=limitingNormalMass ν x.2.2.1 x.2.2.2+2-2*(fourier 1 x.2.1).re :=
  Real.sq_sqrt (bare_radicand hν x).le

end
end SlabHeat3D
