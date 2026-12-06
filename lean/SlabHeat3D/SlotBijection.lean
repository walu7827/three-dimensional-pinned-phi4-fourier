import SlabHeat3D.EnergySeparation
import SlabHeat3D.GibbsFaithful
import SlabHeat3D.SlotCoverage
import SlabHeat3D.SlotLinearity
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

theorem slot_grade_kernel (U A : Matrix I I ℝ) (h : U*A=1)
    {a : SlotArray J (d+2)} (ha : SlotSymmetric a) (e : O U a=0) : a=0 := by
  obtain ⟨f,hf,w⟩ := slot_lower_correction hν hg he U a
  have p := (energy_slots_degree U a).sub hf.pad
  have z := ParityPolynomial.zero (E:=Ph) 0
  have t : v z.temperate=0 := by
    apply Lp.ext
    filter_upwards [(physical_trial_L2 hν hg he z.temperate).coeFn_toLp,Lp.coeFn_zero ℝ 2 G] with x l r
    unfold realTrial
    rw [l,r]
    rfl
  have q := real_trial_faithful hν hg he p.temperate z.temperate
    (w.trans (by rw [e,t]; rfl))
  have r : energySlots U a=f := funext (fun x => sub_eq_zero.mp (congrFun q x))
  exact energy_top_separation U A h ha (r.symm ▸ hf)

theorem slot_grade_injective (U A : Matrix I I ℝ) (h : U*A=1)
    {a b : SlotArray J (d+2)} (ha : SlotSymmetric a) (hb : SlotSymmetric b)
    (w : O U a=O U b) : a=b := by
  have s : SlotSymmetric (a-b) := fun p t => by simp only [Pi.sub_apply,ha p,hb p]
  have q : slotObservableMap hν hg he U (a-b)=0 := by
    rw [map_sub]
    exact sub_eq_zero.mpr w
  exact sub_eq_zero.mp (slot_grade_kernel hν hg he U A h s q)

theorem physical_unique_grade_array (hs : 3*ε<ν^4) (x : Q d) :
    ∃! a : SlotArray J (d+2), SlotSymmetric a ∧ O (hartreeEnergyRoot n M hν hg he hs) a=x := by
  let U := hartreeEnergyRoot n M hν hg he hs
  have h := physical_energy_root_inverse (n:=n) (M:=M) hν hg he hs
  obtain ⟨a,ha,w⟩ := slot_grade_surjective hν hg he U U⁻¹ h.1 x
  exact ⟨a,⟨ha,w⟩,fun _ b => slot_grade_injective hν hg he U U⁻¹ h.2.1 b.1 ha (b.2.trans w.symm)⟩

theorem slot_grade_positive (U A : Matrix I I ℝ) (h : U*A=1)
    {a : SlotArray J (d+2)} (ha : SlotSymmetric a) (p : a≠0) :
    0<⟪(O U a).val,(O U a).val⟫_ℝ/V := by
  have t : (O U a).val≠0 := fun e => p (slot_grade_kernel hν hg he U A h ha (Subtype.ext e))
  rw [real_inner_self_eq_norm_sq]
  exact div_pos (pow_pos (norm_pos_iff.mpr t) _) slab_volume_pos


end
end SlabHeat3D
