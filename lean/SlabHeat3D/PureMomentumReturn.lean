import SlabHeat3D.PureMomentumGram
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

theorem raised_pure_column_zero (A : Matrix I I ℝ) (a : SlotArray J (d+1))
    (t : Fin (d+3) → J) (ht : ∀ r,∃ i,t r=Sum.inr i) : slotRaise A a t=0 := by
  have z (p : Equiv.Perm (Fin (d+3))) : slotInsert A (slotSym a) (slotPerm p t)=0 := by
    obtain ⟨i,hi⟩ := ht (p 0)
    have e : slotPerm p t 0=.inr i := hi
    simp [slotInsert,e,slotCubic,energyPositionRow]
  simp [slotRaise,slotSym,z]

theorem pure_momentum_down_zero (hn : 0<n) (U A : Matrix I I ℝ) (h : A*U=1)
    {b : SlotArray J (d+4)} (pureB : ∀ t,b t≠0 → ∀ r,∃ i,t r=Sum.inr i)
    {f : Ph → ℝ} (hf : Pol (d+4) f) (e : v hf.temperate=(O U b).val) :
    π₁ d (v (physical_trial_generator_temperate ν g ε 0 hf.temperate))=0 := by
  let w := v (physical_trial_generator_temperate ν g ε 0 hf.temperate)
  have m : π₁ d w ∈ Q d := Submodule.starProjection_apply_mem _ _
  obtain ⟨a,_,r⟩ := slot_grade_surjective hν hg he U A h (⟨π₁ d w,m⟩ : Q d)
  have s : (O U a).val=π₁ d w := congrArg Subtype.val r
  have z : slotPair b (slotRaise A a)=0 := by
    apply sum_eq_zero
    intro t _
    by_cases p : b t=0
    · rw [p,zero_mul]
    · rw [raised_pure_column_zero A a t (pureB t p),mul_zero]
  have q := pure_momentum_gram hν hg he U pureB (slot_raise_symmetric A a)
  rw [slotGramError,slotMetric,z,mul_zero,zero_div,sub_zero,
    div_eq_zero_iff,real_inner_comm] at q
  have t := q.resolve_right (ne_of_gt slab_volume_pos)
  have u := slot_descent_pair hν hg he hn U A h a b hf e
  rw [t,mul_zero,s] at u
  exact inner_self_eq_zero.mp u


end
end SlabHeat3D
