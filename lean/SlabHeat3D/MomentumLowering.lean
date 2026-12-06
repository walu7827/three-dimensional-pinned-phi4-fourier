import SlabHeat3D.MomentumHead
import SlabHeat3D.MomentumGrade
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

theorem slot_momentum_remainder (U : Matrix I I ℝ) (i : I) {b : SlotArray J (d+2)}
    (hb : SlotSymmetric b) {f : Ph → ℝ} (hf : Pol (d+2) f) (e : v hf.temperate=(O U b).val) :
    ∃ r, Pol d r ∧ ∀ x, momentumD i f x=
      (((d+1:ℕ):ℝ)+1)*energySlots U (momentumSlice i b) x-momentumD i r x := by
  obtain ⟨r,hr,w⟩ := slot_lower_correction hν hg he U b
  have q := real_trial_faithful hν hg he hf.temperate
    ((energy_slots_degree U b).sub hr.pad).temperate (e.trans w.symm)
  refine ⟨r,hr,fun x => ?_⟩
  rw [q,←momentum_slice_energy U i hb]
  unfold momentumD
  rw [fderiv_fun_sub ((energy_slots_degree U b).temperate.1.differentiable (by simp) x)
    (hr.temperate.1.differentiable (by simp) x),ContinuousLinearMap.sub_apply]

theorem slot_momentum_lowering (U : Matrix I I ℝ) (i : I) {b : SlotArray J (d+3)}
    (hb : SlotSymmetric b) {f : Ph → ℝ} (hf : Pol (d+3) f) (e : v hf.temperate=(O U b).val) :
    v (hf.derivative (momentumDirection i)).temperate=
      (((d+2:ℕ):ℝ)+1) • (O U (momentumSlice i b)).val := by
  let c := ((d+2:ℕ):ℝ)+1
  have m : v hf.temperate ∈ Q (d+1) := by rw [e]; exact (O U b).property
  have k := momentum_exact_grade hν hg he i hf m
  obtain ⟨r,hr,t⟩ := slot_momentum_remainder hν hg he U i hb hf e
  have p : Pol d (fun x => energySlots U (c • momentumSlice i b) x-momentumD i f x) := by
    have u : (fun x => energySlots U (c • momentumSlice i b) x-momentumD i f x)=momentumD i r := by
      funext x
      rw [t]
      simp only [energySlots,slotEval,slotPair,Pi.smul_apply,smul_eq_mul,mul_assoc,←Finset.mul_sum,c,
        sub_sub_cancel]
    rw [u]
    exact hr.derivative _
  have z : π₁ d (v (hf.derivative (momentumDirection i)).temperate)=
      v (hf.derivative (momentumDirection i)).temperate := Submodule.starProjection_eq_self_iff.mpr k
  have s := slot_projection_of_remainder hν hg he U (c • momentumSlice i b)
    (hf.derivative (momentumDirection i)).temperate p
  rw [slot_observable_scale] at s
  exact z.symm.trans s


end
end SlabHeat3D
