import SlabHeat3D.EnergySlice
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open ProbabilityTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory
open scoped Matrix
variable {n M d : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Ph" => Phase n M
local notation "Pol" => ParityPolynomial (Phase n M)

open ParityPolynomial

private def shortDegree : ℕ → (Ph → ℝ) → Prop
  | 0, f => f=fun _ => 0
  | 1, f => f=fun _ => 0
  | k+2, f => Pol k f

private theorem shortDerivative {f : Ph → ℝ} (p : shortDegree (d+1) f)
    (z : Ph) (c : ℝ) : shortDegree d (fun x => c*directional z f x) := by
  match d with
  | 0 =>
    change f=fun _ => 0 at p
    subst f
    simp [shortDegree,directional]
  | 1 =>
    have t := derivative_zero (show Pol 0 f from p) z
    simp [shortDegree,t]
  | k+2 => exact ((show Pol (k+1) f from p).derivative z).scale c

private theorem shortTop (U A : Matrix I I ℝ) (h : U*A=1)
    {a : SlotArray J d} (ha : SlotSymmetric a) (p : shortDegree d (energySlots U a)) : a=0 := by
  induction d with
  | zero =>
    change energySlots U a=fun _ => 0 at p
    have e := congrFun p 0
    funext t
    simpa [energySlots,slotEval,slotPair,slotWeight,Subsingleton.elim t (default : Fin 0 → J)] using e
  | succ k ih =>
    have w (i : J) : (fun t => a (slotCons i t))=0 := by
      apply ih (slot_slice_symmetric ha i)
      have e : energySlots U (fun t => a (slotCons i t))=
          fun x => ((k:ℝ)+1)⁻¹*directional (decodeEnergy A (Pi.single i 1)) (energySlots U a) x := by
        funext x
        rw [directional,energy_slice_direction U A h ha]
        exact (inv_mul_cancel_left₀ (by positivity : (k:ℝ)+1≠0) _).symm
      rw [e]
      exact shortDerivative p _ _
    funext t
    have s : slotCons (t 0) (slotTail t)=t := Fin.cons_self_tail t
    exact (congrArg a s.symm).trans (congrFun (w (t 0)) (slotTail t))

theorem energy_top_separation (U A : Matrix I I ℝ) (h : U*A=1)
    {a : SlotArray J (d+2)} (ha : SlotSymmetric a) (p : Pol d (energySlots U a)) : a=0 :=
  shortTop U A h ha p


end
end SlabHeat3D
