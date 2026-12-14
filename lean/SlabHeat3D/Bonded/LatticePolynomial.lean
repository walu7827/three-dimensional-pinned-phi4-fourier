import SlabHeat3D.LatticePolynomial
import SlabHeat3D.Bonded.Base
import SlabHeat3D.Bonded.Energy
import SlabHeat3D.Bonded.GibbsPositions
import SlabHeat3D.Bonded.GibbsSource
import SlabHeat3D.Bonded.GibbsTemperate
import SlabHeat3D.Bonded.Nonexplosion
import SlabHeat3D.Bonded.PotentialWork
import SlabHeat3D.Bonded.Preparation
import SlabHeat3D.Bonded.PreparedMoment
import SlabHeat3D.Bonded.QuarticHessian
import SlabHeat3D.Bonded.Slab
import SlabHeat3D.Bonded.Trajectory
namespace SlabHeat3D.Bonded
open Function MeasureTheory
noncomputable section
variable {n M : ℕ} [NeZero M]
variable [BondWeights n]
local notation "Ph" => Phase n M
local notation "Pol" => ParityPolynomial (Phase n M)

private theorem polysum {ι : Type*} [Fintype ι] {d : ℕ} {f : ι → Ph → ℝ} (h : ∀ i,Pol d (f i)) :
    Pol d (fun x => ∑ i,f i x) := ParityPolynomial.finset_sum Finset.univ (fun i _ => h i)

private theorem linear_drift {d f} (h : Pol d f) {l} (hl : Pol 1 l) (v : Ph) :
    Pol d (fun x => l x*ParityPolynomial.directional v f x) := by
  cases d with
  | zero => rw [h.derivative_zero]; simpa using ParityPolynomial.zero (E:=Ph) 0
  | succ d => simpa only [Nat.add_comm 1 d] using hl.mul (h.derivative v)

private theorem cubic_drift {d f} (h : Pol d f) {l} (hl : Pol 3 l) (v : Ph) :
    Pol (d+2) (fun x => l x*ParityPolynomial.directional v f x) := by
  cases d with
  | zero => rw [h.derivative_zero]; simpa using ParityPolynomial.zero (E:=Ph) 2
  | succ d => simpa only [show 3+d=d+1+2 by omega] using hl.mul (h.derivative v)

private theorem second_diffusion {d f} (h : Pol d f) (v : Ph) :
    Pol d (ParityPolynomial.directional v (ParityPolynomial.directional v f)) := by
  cases d with
  | zero => rw [h.derivative_zero]; exact (ParityPolynomial.zero (E:=Ph) 1).derivative v
  | succ d => cases d with
    | zero => rw [(h.derivative v).derivative_zero]; exact ParityPolynomial.zero _
    | succ k => exact ((h.derivative v).derivative v).pad

/-- The pinning cubic is the entire change from the harmonic force.
The spring matrix, including the actual ends, is kept unchanged. -/
theorem physical_quartic_force_difference (ν g ε : ℝ) (i : Site n M) (x : Ph) :
    positionD i (energy ν g ε) x=positionD i (energy ν g 0) x+ε*(x.1 i)^3 := by
  have H (e : ℝ) := congrArg (fun v : Ph => v.2 i) (physical_drift_split ν g e x)
  have eq (e : ℝ) : -positionD i (energy ν g e) x-friction i*x.2 i=
      (harmonicSlabDrift ν g x).2 i-e*(x.1 i)^3 := H e
  linarith only [eq ε,eq 0]

end
end SlabHeat3D.Bonded
