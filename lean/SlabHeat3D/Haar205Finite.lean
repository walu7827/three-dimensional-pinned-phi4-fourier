import SlabHeat3D.Haar205Symbol
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

open scoped ComplexConjugate
variable {n M : ℕ} [NeZero M]
variable {ν : ℝ}
local notation "I" => Site n M
local notation "J" => SlabCoord I

def finiteReturn205 (ν t : ℝ) (k : SlabGrid n M) (j : Bool) :=
  gridCube205 ν t k*barePolarFlow ν t (gridPoint 0 k) true j

def finiteSymbol205 (ν T : ℝ) (k : SlabGrid n M) : Matrix Bool Bool ℂ :=
  Matrix.of fun i j =>
    if i then -6*(∫ t in Icc (0:ℝ) T,finiteReturn205 ν t k j)
    else if j then 6*(bareFrequency ν (gridPoint 0 k):ℂ)⁻¹*gridCube205 ν 0 k else 0

theorem finite_cont205 (p : 0<ν) (k : SlabGrid n M) (j : Bool) :
    Continuous (fun t => finiteReturn205 ν t k j) := by
  apply Continuous.mul _ ((polar_cont205 ν true j).curry_left (y:=(gridPoint 0 k).2))
  unfold gridCube205 bareGridLine
  have c (l : SlabGrid n M) : Continuous (fun t => link205 ν t (gridPoint 0 l)) :=
    (link_cont205 p).curry_left (y:=(gridPoint 0 l).2)
  apply continuous_finset_sum
  intro z _
  apply continuous_const.mul
  apply Continuous.pow
  apply Continuous.div_const
  exact continuous_finset_sum _ (fun l _ => continuous_const.mul (c l))

theorem finite_action205 (p : 0<ν) (T : ℝ) (v : J → ℂ) (k : SlabGrid n M) (i : Bool) :
    gridPair (complexStiffness (periodicCut205 ν T) *ᵥ v) k i=
      ∑ j,finiteSymbol205 ν T k i j*gridPair v k j := by
  rw [grid_cut205 p]
  simp only [finiteSymbol205,of_apply,bare_flow_polar p]
  split
  · simp only [mul_sum,←mul_assoc]
    change -6*(∫ t in Icc (0:ℝ) T,∑ j,finiteReturn205 ν t k j*gridPair v k j)=_
    rw [integral_finset_sum (f:=fun j t => finiteReturn205 ν t k j*gridPair v k j) _ (fun j _ => ((finite_cont205 p k j).mul
      (continuous_const (y:=gridPair v k j))).integrableOn_Icc),mul_sum]
    simp only [integral_mul_const,mul_assoc]
  · simp [mul_assoc]

end
end SlabHeat3D.EulerSum
