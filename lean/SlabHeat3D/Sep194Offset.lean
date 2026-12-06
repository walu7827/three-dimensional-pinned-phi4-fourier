import SlabHeat3D.Sep194Marked
import SlabHeat3D.Sep194Pick
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter Matrix
open scoped Matrix Topology Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
variable {n M k d : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "Mat" => Matrix I I ℝ
local notation "X" => ComplexSlots J k
local notation "V" => slabVolume n M
local notation "Sh" => Equiv.Perm I
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s

open Fin.CommRing

theorem displaced194 (H : Mat) (e : MarkLayout k d) (K : X) {b : ℝ}
    (h : ∀ (u v : Sh) (i j : Bool),
      cLength (test194 e (pick194 (shortChart H⁻¹) i) (pick194 (shortChart H⁻¹) j)
        u v K)/Real.sqrt V≤b) (z : RelativeStep) (c : Fin 2 → Bool) :
    cLength (offset193 z H 0 e c K)/Real.sqrt V≤b := by
  apply (offset193_le _ _ _ _ _ _).trans
  have t := h (Equiv.refl _) (Equiv.addRight (wrapStep n M z)) (c 0) (c 1)
  rw [pick_chart194,pick_chart194,physical194] at t
  have eq : ![c 0,c 1]=c := by funext i; fin_cases i <;> rfl
  rw [eq] at t
  exact t

/-- The right factor in the first-order times first-order term of
(194). Read the two legs *after* the transpose acts on one of them. -/
theorem selected194 (K : ComplexSlots J (k+1)) {b : ℝ} (bp : 0≤b)
    (h : ∀ i : Fin (k+1),∀ e : MarkLayout (k+1) ((k+1)-2),
      cLength (offset193 (0,0,0) U 0 e ![false,false] (driftLeg U i K))/Real.sqrt V≤b) :
    layerSize (selectedDrift U U⁻¹ K)≤(k+1:ℕ)^2*((1+1/ν)^2*(2*b)) := by
  have vp : 0<Real.sqrt V := Real.sqrt_pos.mpr slab_volume_pos
  have single (q : LegPair (k+1)) (i : Fin (k+1)) :
      cLength (twoLegAction U⁻¹ q (driftLeg U i K))≤(1+1/ν)^2*(b*Real.sqrt V) := by
    have t := h i (pairLayout q)
    rw [same195,timed_read_zero] at t
    exact (two_leg_read_bound p zero_le_one a s q _).trans
      (mul_le_mul_of_nonneg_left ((div_le_iff₀ vp).mp t) (sq_nonneg _))
  have bound (q : LegPair (k+1)) :
      cLength (twoLegAction U⁻¹ q (fun z => ∑ i ∈ q.val,driftLeg U i K z))≤
        2*((1+1/ν)^2*(b*Real.sqrt V)) := by
    have eq : twoLegAction U⁻¹ q (fun z => ∑ i ∈ q.val,driftLeg U i K z)=
        fun z => ∑ i ∈ q.val,twoLegAction U⁻¹ q (driftLeg U i K) z := by
      funext z
      simp only [twoLegAction,mul_sum]
      exact sum_comm
    rw [eq]
    simpa only [leg_pair_card,Nat.cast_ofNat] using coeff_sum q.val
      (fun i => twoLegAction U⁻¹ q (driftLeg U i K)) _ (fun i _ => single q i)
  have t := coeff_sum univ _ _ (fun q _ => bound q)
  rw [card_univ] at t
  apply (div_le_iff₀ vp).mpr
  exact (t.trans (mul_le_mul_of_nonneg_right (pair_count _) (by positivity))).trans_eq (by ring)

end
end SlabHeat3D.EulerSum
