import SlabHeat3D.HarmonicCreation
import SlabHeat3D.TrajectoryGenerator
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open scoped Matrix ContDiff Interval
variable {n M k : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "I" => Site n M
local notation "Ph" => Phase n M
local notation "Mat" => Matrix I I ℝ
local notation "TG" => Function.HasTemperateGrowth
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "unitSpring" => (by norm_num : (0:ℝ)≤1)
local notation "W" => hartreeEnergyRoot n M hν unitSpring he hs
local notation "D" => energyDriftMatrix W

private theorem mixed_energy (A : Mat) {f : Ph → ℝ} (hf : TG f) (x : Ph) (i j : J) :
    energyPartial A i (energyPartial A j f) x=energyPartial A j (energyPartial A i f) x := by
  have h := hf.1.contDiffAt (x:=x)
  have e (u v : Ph) : fderiv ℝ (fun y => fderiv ℝ f y u) x v =
      fderiv ℝ (fderiv ℝ f) x v u := by
    have d := (h.fderiv_right (m:=∞) (by simp)).differentiableAt (by simp)
    rw [(d.hasFDerivAt.clm_apply (hasFDerivAt_const (𝕜:=ℝ) u x)).fderiv]
    simp
  unfold energyPartial
  rw [e,e]
  exact h.isSymmSndFDerivAt (by simp; exact WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)) _ _

/-- The skew blocks cancel against the symmetric Hessian. The remaining
diagonal counts both face noises, including coincident faces. -/
theorem wick_bath_trace {f : Ph → ℝ} (hf : TG f) (x : Ph) :
    (∑ j,∑ i,D j i*energyPartial W⁻¹ i (energyPartial W⁻¹ j f) x)=
      -((∑ a,momentumD (left a) (momentumD (left a) f) x)+
        ∑ a,momentumD (right a) (momentumD (right a) f) x) := by
  let H := fun j i : J => energyPartial W⁻¹ i (energyPartial W⁻¹ j f) x
  have cross : (∑ s : I,∑ t : I,W s t*H (.inl s) (.inr t))=
      ∑ s : I,∑ t : I,W s t*H (.inr s) (.inl t) := by
    rw [sum_comm]
    refine sum_congr rfl fun s _ => sum_congr rfl fun t _ => ?_
    have e : W t s=W s t := congrArg (fun A : Mat => A s t) (forward_root_symmetric hν unitSpring he hs)
    rw [e,show H (.inl t) (.inr s)=H (.inr s) (.inl t) from mixed_energy _ hf _ _ _]
  have diag (s : I) : H (.inr s) (.inr s)=momentumD s (momentumD s f) x := by
    rw [energy_momentum_partial hν unitSpring he hs,show momentumD s f=energyPartial W⁻¹ (.inr s) f from
      funext fun y => energy_momentum_partial hν unitSpring he hs f y s]
  change (∑ j,∑ i,D j i*H j i)=_
  rw [←sum_friction (fun s => momentumD s (momentumD s f) x)]
  simp [Fintype.sum_sum_type,energyDriftMatrix,Matrix.diagonal_apply,ite_mul,
    sum_add_distrib,diag,cross]

end
end SlabHeat3D
