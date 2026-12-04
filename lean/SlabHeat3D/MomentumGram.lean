import SlabHeat3D.MomentumLowering
import SlabHeat3D.MomentumPairing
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

variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
local notation "G" => gibbs n M ν g ε
local notation "H" => Lp ℝ 2 G
local notation "π₁" => gibbsGradeProjection (n:=n) (M:=M) hν hg he
local notation "Q" => gibbsNextGrade (n:=n) (M:=M) hν hg he
local notation "v" => realTrial hν hg he
local notation "O" => slotObservable hν hg he
local notation "V" => slabVolume n M

theorem momentum_gram_step (U : Matrix I I ℝ) (i : I) (a : SlotArray J (d+2))
    {b : SlotArray J (d+3)} (hb : SlotSymmetric b) :
    ⟪(O U (momentumHead i a)).val,(O U b).val⟫_ℝ=
      (((d+2:ℕ):ℝ)+1)*⟪(O U a).val,(O U (momentumSlice i b)).val⟫_ℝ := by
  obtain ⟨r,hr,e⟩ := slot_lower_correction hν hg he U b
  have p := (energy_slots_degree U b).sub hr.pad
  rw [momentum_head_pair hν hg he U i a p e,slot_momentum_lowering hν hg he U i hb p e,
    real_inner_smul_right]
  exact congrArg (fun x : ℝ => (((d+2:ℕ):ℝ)+1)*x)
    (grade_left_pair hν hg he (O U (momentumSlice i b)).property
      (v (energy_slots_degree U a).temperate)).symm

theorem momentum_gram_error_step (U : Matrix I I ℝ) (i : I) (a : SlotArray J (d+2))
    {b : SlotArray J (d+3)} (hb : SlotSymmetric b) :
    slotGramError hν hg he U (momentumHead i a) b=
      (((d+2:ℕ):ℝ)+1)*slotGramError hν hg he U a (momentumSlice i b) := by
  rw [slotGramError,slotGramError,momentum_gram_step hν hg he U i a hb,momentum_head_metric]
  ring

include hν hg he in
theorem momentum_linear_pair (U : Matrix I I ℝ) (i : I) (a : SlotArray J 1) :
    (∫ x,x.2 i*energySlots U a x ∂G)=a (fun _ => .inr i) := by
  letI := gibbs_probability (n:=n) (M:=M) hν hg he
  have ha : SlotSymmetric a := by
    intro p t
    have w : slotPerm p t=t := funext (fun k => congrArg t (Subsingleton.elim (p k) k))
    rw [w]
  have w (x : Ph) : momentumD i (energySlots U a) x=a (fun _ => .inr i) := by
    have t := momentum_slice_energy (d:=0) U i ha x
    have k (z : Fin 0 → J) : slotCons (.inr i) z=fun _ => .inr i := by
      funext j
      rw [show j=0 by omega,slot_head_cons]
    simpa [energySlots,slotEval,slotPair,momentumSlice,k,slotWeight] using t
  have q := momentum_grade_parts hν hg he i (Function.HasTemperateGrowth.const 1)
    (energy_slots_degree U a).temperate
  simp_rw [w] at q
  simpa [momentumD] using q.symm

theorem momentum_quadratic_pair (U : Matrix I I ℝ) (i k : I)
    (a : SlotArray J 1) (ha : ∀ x,energySlots U a x=x.2 k)
    {b : SlotArray J 2} (hb : SlotSymmetric b) :
    ⟪(O U (momentumHead i a)).val,(O U b).val⟫_ℝ=
      2*momentumSlice i b (fun _ => .inr k) := by
  obtain ⟨r,hr,e⟩ := slot_lower_correction hν hg he U b
  have p := (energy_slots_degree U b).sub hr.pad
  obtain ⟨s,hs,t⟩ := slot_momentum_remainder hν hg he U i hb p e
  have z : momentumD i s=fun _ => 0 := hs.derivative_zero _
  rw [momentum_head_pair hν hg he U i a p e,real_trial_inner]
  change (∫ x,energySlots U a x*momentumD i (fun y => energySlots U b y-r y) x ∂G)=_
  simp_rw [ha,t,z,sub_zero,mul_left_comm ( _ : ℝ) ((((0+1:ℕ):ℝ)+1)) (energySlots U _ _)]
  rw [integral_const_mul,momentum_linear_pair hν hg he]
  norm_num


end
end SlabHeat3D
