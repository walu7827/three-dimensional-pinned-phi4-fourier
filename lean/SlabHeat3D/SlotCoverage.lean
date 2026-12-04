import SlabHeat3D.EnergyTopExpansion
import SlabHeat3D.SlotSizes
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

theorem slot_grade_surjective (U A : Matrix I I ℝ) (h : A*U=1) (x : Q d) :
    ∃ a : SlotArray J (d+2), SlotSymmetric a ∧ O U a=x := by
  obtain ⟨f,w⟩ := x.property.1
  have p : Pol (d+2) f.val := f.property
  change v p.temperate=x.val at w
  obtain ⟨a,r,hr,e⟩ := energy_top_expansion U A h p
  have b := energy_slots_degree U a
  have t : v p.temperate=v b.temperate+v hr.temperate := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_add (v b.temperate) (v hr.temperate),
      (physical_trial_L2 hν hg he p.temperate).coeFn_toLp,
      (physical_trial_L2 hν hg he b.temperate).coeFn_toLp,
      (physical_trial_L2 hν hg he hr.temperate).coeFn_toLp] with y s l m k
    rw [s,Pi.add_apply]
    unfold realTrial
    rw [l,m,k,e]
  refine ⟨slotSym a,slot_sym_symmetric a,?_⟩
  rw [slot_observable_sym]
  apply Subtype.ext
  have q : π₁ d x.val=x.val := Submodule.starProjection_eq_self_iff.mpr x.property
  have u : π₁ d (v hr.temperate)=0 := gibbs_next_grade_kills_lower hν hg he hr
  rw [←w,t,map_add,u,add_zero] at q
  exact q.trans (t.symm.trans w)

/-- Turn testing against every symmetric top array into the full physical
norm. Only lower control on the test grade is required. -/
theorem slot_grade_test (U A : Matrix I I ℝ) (h : A*U=1)
    (lower : ∀ a : SlotArray J (d+2), SlotSymmetric a → slotSize V a≤2*volumeNorm V (O U a).val)
    {z : H} (hz : z ∈ Q d) {B : ℝ} (hB : 0≤B)
    (test : ∀ a : SlotArray J (d+2), SlotSymmetric a →
      |⟪(O U a).val,z⟫_ℝ/V|≤slotSize V a*B) :
    volumeNorm V z≤2*B := by
  obtain ⟨a,ha,w⟩ := slot_grade_surjective hν hg he U A h (⟨z,hz⟩ : Q d)
  have e : (O U a).val=z := congrArg Subtype.val w
  have q := (test a ha).trans (mul_le_mul_of_nonneg_right (lower a ha) hB)
  rw [e,real_inner_self_eq_norm_sq,←volume_norm_sq slab_volume_pos,abs_of_nonneg (sq_nonneg _)] at q
  by_cases t : volumeNorm V z≤0
  · exact t.trans (by positivity)
  exact le_of_mul_le_mul_left (by nlinarith only [q] : volumeNorm V z*volumeNorm V z≤volumeNorm V z*(2*B)) (lt_of_not_ge t)


end
end SlabHeat3D
