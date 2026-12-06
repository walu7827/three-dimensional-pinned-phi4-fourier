import SlabHeat3D.ReturnTimeBound
import SlabHeat3D.WickInsertion
import SlabHeat3D.HarmonicFourthInput
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open scoped Interval ContDiff
open scoped Matrix
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "Ph" => Phase n M
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4) (hn : 0<n)
local notation "unitSpring" => (zero_le_one : (0:ℝ)≤1)
local notation "W" => hartreeEnergyRoot n M hν unitSpring he hs
local notation "ρ" => referenceGibbs W
open ProbabilityTheory
local notation "D" => decodeEnergy W⁻¹

theorem fourth_head_label {k : ℕ} (i : J) (a : Fin k → J) (x : Ph) :
    energyAppell W ρ (slotCons i a) x=
      energyChart W x i*energyAppell W ρ a x-energyPartial W⁻¹ i (energyAppell W ρ a) x := by
  have z : Function.update (slotCons i a) 0 i=slotCons i a := by
    simpa only [slot_head_cons] using Function.update_eq_self (f:=slotCons i a) (a:=0)
  have b := harmonic_insertion hν he hs (slotCons i a) 0 i x
  rw [paired_tail_zero,slot_tail_cons,z] at b
  exact b.symm

/-- R9 §3. Inserting a row subtracts all its internal contractions. -/
theorem fourth_attach_read {k : ℕ} (p : J → ℝ) (K : ComplexSlots J k) (x : Ph) :
    energyAppellTensor W ρ (attachLeg p K) x=
      (chartRead W p x:ℂ)*energyAppellTensor W ρ K x-
        fderiv ℝ (energyAppellTensor W ρ K) x (D p) := by
  have d (a : Fin k → J) : HasFDerivAt (fun y => (energyAppell W ρ a y:ℂ)*K a)
      (K a • Complex.ofRealCLM.comp (fderiv ℝ (energyAppell W ρ a) x)) x :=
    (Complex.ofRealCLM.hasFDerivAt.comp x
      ((energy_appell_growth W ρ a).1.differentiable (by simp) x).hasFDerivAt).mul_const (K a)
  have u : p=∑ i,p i • (Pi.single i 1 : J → ℝ) := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply,mul_ite]
  have g (a : Fin k → J) : fderiv ℝ (energyAppell W ρ a) x (D p)=
      ∑ i,p i*energyPartial W⁻¹ i (energyAppell W ρ a) x := by
    conv_lhs => rw [u]
    simp [map_sum,energyPartial]
  unfold energyAppellTensor
  rw [sum_slot_head,chart_read_value,(HasFDerivAt.fun_sum (u:=univ) (fun a _ => d a)).fderiv,
    ContinuousLinearMap.sum_apply]
  simp only [fourth_head_label hν he hs,attachLeg,slot_head_cons,slot_tail_cons,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,Complex.ofRealCLM_apply,g,
    smul_eq_mul,dotProduct,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_sub]
  simp only [sum_mul,mul_sum]
  conv_rhs => lhs; rw [sum_comm]
  conv_rhs => rhs; rw [sum_comm]
  rw [←sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [←sum_sub_distrib]
  exact sum_congr rfl fun a _ => by ring

end
end SlabHeat3D
