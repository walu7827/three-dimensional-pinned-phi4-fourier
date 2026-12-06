import SlabHeat3D.LinearGradeEndpoint
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory
open scoped Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {n M k : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "T" => symmetricTensors J (k+3)
local notation "V" => slabVolume n M

variable {ν g ε : ℝ} (p : 0<ν) (hg : 0≤g) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p hg he hs
local notation "L" => (1+1/ν)^2
local notation "b₀" => ((k+3:ℕ):ℝ)^2*L

/-- The first variation of the upper Gram sees two positions.
Reversal of the entire input leaves their common-site norm unchanged. -/
theorem reverse_pairs195 (K : T) :
    layerSize (allPairs U⁻¹ (reverseTensor K).val)≤b₀*pairAtZero U⁻¹ K.val := by
  have vp := Real.sqrt_pos_of_pos (slab_volume_pos (n:=n) (M:=M))
  have pp := pair_at_zero_nonneg U⁻¹ K.val
  have h (s : LegPair (k+3)) :
      cLength (twoLegAction U⁻¹ s (reverseTensor K).val)≤
        L*(pairAtZero U⁻¹ K.val*Real.sqrt V) := by
    refine (two_leg_read_bound p hg he hs s _).trans ?_
    rw [reverse_position_read]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ vp).mp
      (same_site_le _ _ s false false)) (sq_nonneg _)
  have t := coeff_sum univ _ _ (fun s _ => h s)
  rw [card_univ] at t
  unfold layerSize
  apply (div_le_iff₀ vp).mpr
  exact (t.trans (mul_le_mul_of_nonneg_right (pair_count (k+3)) (by positivity))).trans_eq (by ring)

end
end SlabHeat3D.EulerSum
