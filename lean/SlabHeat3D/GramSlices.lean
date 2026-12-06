import SlabHeat3D.GramColumns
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
local notation "Y" => gradeValue hν hg he
local notation "F" => gramDefect hν hg he

theorem grade_value_momentum_step (U : Matrix I I ℝ) (i : I) (a : SlotArray J (d+1))
    {b : SlotArray J (d+2)} (hb : SlotSymmetric b) :
    ⟪Y U (d+1) (momentumHead i a),Y U (d+1) b⟫_ℝ=
      (((d+1:ℕ):ℝ)+1)*⟪Y U d a,Y U d (momentumSlice i b)⟫_ℝ := by
  cases d with
  | succ k => exact momentum_gram_step hν hg he U i a hb
  | zero =>
    obtain ⟨r,hr,e⟩ := slot_lower_correction hν hg he U b
    have p := (energy_slots_degree U b).sub hr.pad
    obtain ⟨s,hs,t⟩ := slot_momentum_remainder hν hg he U i hb p e
    have z : momentumD i s=fun _ => 0 := hs.derivative_zero _
    simp only [gradeValue]
    rw [momentum_head_pair hν hg he U i a p e,real_trial_inner,real_trial_inner]
    change (∫ x,energySlots U a x*momentumD i (fun y => energySlots U b y-r y) x ∂G)=_
    simp_rw [t,z,sub_zero,mul_left_comm (energySlots U a _) ((((0+1:ℕ):ℝ)+1)) (energySlots U _ _)]
    rw [integral_const_mul]

theorem gram_slice_step (U : Matrix I I ℝ) {a : SlotArray J (d+2)} (ha : SlotSymmetric a)
    (i : I) (t : Fin (d+1) → J) :
    F U (d+1) a (slotCons (.inr i) t)=F U d (momentumSlice i a) t := by
  rw [gramDefect,gramDefect,point_slot_momentum,grade_value_momentum_step hν hg he U i _ ha,
    Nat.factorial_succ (d+1),Nat.cast_mul,Nat.cast_add_one (d+1)]
  rw [mul_div_mul_left _ _ (by positivity : (((d+1:ℕ):ℝ)+1)≠0)]
  rfl

theorem gram_slice_base (U : Matrix I I ℝ) (a : SlotArray J 1) (i : I) (t : Fin 0 → J) :
    F U 0 a (slotCons (.inr i) t)=0 := by
  have w : slotCons (.inr i) t=fun _ => .inr i := by
    funext r
    rw [show r=0 by omega,slot_head_cons]
  rw [gramDefect,gradeValue,gradeValue,real_trial_inner,w]
  have e (x : Ph) : energySlots U (pointSlot (fun _ : Fin 1 => .inr i)) x=x.2 i := by
    rw [energySlots,point_slot_eval]
    simp [slotWeight,energyChart]
  simp_rw [e,momentum_linear_pair hν hg he U i a]
  norm_num


end
end SlabHeat3D
