import SlabHeat3D.MomentumGram
import SlabHeat3D.PointSlots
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

theorem pure_momentum_column (U : Matrix I I ℝ) (t : Fin (d+2) → J)
    (ht : ∀ r, ∃ i, t r=Sum.inr i) {b : SlotArray J (d+2)} (hb : SlotSymmetric b) :
    ⟪(O U (pointSlot t)).val,(O U b).val⟫_ℝ=((d+2).factorial:ℝ)*b t := by
  induction d with
  | zero =>
    obtain ⟨i,hi⟩ := ht 0
    obtain ⟨k,hk⟩ := ht (Fin.succ (0 : Fin 1))
    have w : t=slotCons (.inr i) (fun _ => .inr k) := by
      funext j
      refine Fin.cases ?_ (fun r => ?_) j
      · simpa using hi
      · rw [show r=0 by omega]
        simpa [slotCons] using hk
    have q (x : Ph) : energySlots U (pointSlot (fun _ : Fin 1 => .inr k)) x=x.2 k := by
      rw [energySlots,point_slot_eval]
      simp [slotWeight,energyChart]
    rw [w,point_slot_momentum,momentum_quadratic_pair hν hg he U i k _ q hb]
    norm_num [momentumSlice,Nat.factorial]
  | succ d ih =>
    obtain ⟨i,hi⟩ := ht 0
    let u := slotTail t
    have w : t=slotCons (.inr i) u := by rw [←hi]; exact (Fin.cons_self_tail t).symm
    have s : SlotSymmetric (momentumSlice i b) := slot_slice_symmetric hb _
    have r := ih u (fun k => ht k.succ) s
    rw [w,point_slot_momentum,momentum_gram_step hν hg he U i _ hb,r]
    change _=(((d+2)+1).factorial:ℝ)*momentumSlice i b u
    rw [Nat.factorial_succ (d+2),Nat.cast_mul,Nat.cast_add_one (d+2),mul_assoc]

/-- Only the left array is supported on momentum words. The other may
mix positions and momenta arbitrarily, provided it is symmetric. -/
theorem pure_momentum_gram (U : Matrix I I ℝ) {a b : SlotArray J (d+2)}
    (ha : ∀ t,a t≠0 → ∀ r,∃ i,t r=Sum.inr i) (hb : SlotSymmetric b) :
    slotGramError hν hg he U a b=0 := by
  let L := slotObservableMap hν hg he (d:=d) U
  have w : (O U a).val=∑ t,a t • (O U (pointSlot t)).val := by
    have e := congrArg L (point_slot_expansion a)
    rw [map_sum] at e
    simp_rw [map_smul] at e
    exact (congrArg Subtype.val e.symm).trans (by simp [L,slotObservableMap])
  rw [slotGramError,w,sum_inner,slotMetric,slotPair,Finset.mul_sum]
  apply sub_eq_zero.mpr
  congr 1
  apply sum_congr rfl
  intro t _
  rw [real_inner_smul_left]
  by_cases z : a t=0
  · simp [z]
  rw [pure_momentum_column hν hg he U t (ha t z) hb]
  ring

theorem pure_momentum_isometry (U : Matrix I I ℝ) {a : SlotArray J (d+2)}
    (ha : ∀ t,a t≠0 → ∀ r,∃ i,t r=Sum.inr i) (s : SlotSymmetric a) :
    volumeNorm V (O U a).val=slotSize V a := by
  have e := pure_momentum_gram hν hg he U ha s
  rw [slotGramError,real_inner_self_eq_norm_sq] at e
  have w : volumeNorm V (O U a).val ^ 2=slotSize V a ^ 2 := by
    rw [volume_norm_sq slab_volume_pos,slot_size_sq slab_volume_pos]
    exact sub_eq_zero.mp e
  exact (sq_eq_sq₀ (by unfold volumeNorm; positivity) (Real.sqrt_nonneg _)).mp w


end
end SlabHeat3D
