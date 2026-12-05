import SlabHeat3D.PairMatrixBounds
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
open Matrix
open scoped Matrix MatrixOrder
variable {n : ℕ}
local notation "N" => Fin (n+1)
variable {M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "I" => Site n M
local notation "oneSpring" => (by norm_num : (0:ℝ)≤1)
local notation "Mat" => Matrix J J ℂ
local notation "R" => I × I → ℂ
local notation "V" => slabVolume n M

/-- R5 (40). All four factors use the same pair of sites. -/
def fourMean (a b c d : R) :=
  (∑ z,a z*b z*c z*d z)/(V:ℂ)

private theorem four_mean_one (a b c d : R) {H δ : ℝ}
    (ha : cLength a≤Real.sqrt V*δ) (hb : cLength b≤Real.sqrt V*H)
    (hc : ∀ z,‖c z‖≤H) (hd : ∀ z,‖d z‖≤H) :
    ‖fourMean a b c d‖≤H^3*δ := by
  have p := slab_volume_pos (n:=n) (M:=M)
  have q : 0≤Real.sqrt V*δ := (coeff_nonneg a).trans ha
  rw [fourMean,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos p,div_le_iff₀ p]
  calc
    _ ≤ ∑ z,‖a z*b z*c z*d z‖ := norm_sum_le _ _
    _ ≤ ∑ z,‖a z‖*‖b z‖*H^2 := by
      apply sum_le_sum
      intro z _
      rw [norm_mul,norm_mul,norm_mul,mul_assoc _ ‖c z‖,sq]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (hc z) (hd z) (norm_nonneg _) ((norm_nonneg _).trans (hc z)))
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ ≤ (Real.sqrt V*δ)*(Real.sqrt V*H)*H^2 := by
      rw [←Finset.sum_mul]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      exact (Real.sum_mul_le_sqrt_mul_sqrt _ (fun z => ‖a z‖) (fun z => ‖b z‖)).trans
        (mul_le_mul ha hb (coeff_nonneg b) q)
    _ = _ := by
      rw [show Real.sqrt V*δ*(Real.sqrt V*H)=Real.sqrt V^2*δ*H by ring,Real.sq_sqrt p.le]
      ring

/-- Entry, HS and difference bounds needed when a factor in (40) changes. -/
structure SliceComparison (H δ : ℝ) (a b : R) : Prop where
  first : ∀ z,‖a z‖≤H
  second : ∀ z,‖b z‖≤H
  leftLength : cLength a≤Real.sqrt V*H
  rightLength : cLength b≤Real.sqrt V*H
  difference : cLength (a-b)≤Real.sqrt V*δ

theorem four_mean_difference {H δ : ℝ} {a b c d a' b' c' d' : Site n M × Site n M → ℂ}
    (ha : SliceComparison H δ a a') (hb : SliceComparison H δ b b')
    (hc : SliceComparison H δ c c') (hd : SliceComparison H δ d d') :
    ‖fourMean a b c d-fourMean a' b' c' d'‖≤4*(H^3*δ) := by
  have e : fourMean a b c d-fourMean a' b' c' d'=
      (fourMean (a-a') b c d+fourMean (b-b') a' c d)+
      (fourMean (c-c') a' b' d+fourMean (d-d') a' b' c') := by
    unfold fourMean
    rw [←sub_div,←add_div,←add_div,←add_div,←sum_sub_distrib,←sum_add_distrib,
      ←sum_add_distrib,←sum_add_distrib]
    congr 1
    apply sum_congr rfl
    intro z _
    simp only [Pi.sub_apply]
    ring
  rw [e,show 4*(H^3*δ)=(H^3*δ+H^3*δ)+(H^3*δ+H^3*δ) by ring]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_))
    ((norm_add_le _ _).trans (add_le_add ?_ ?_)))
  · exact four_mean_one _ _ _ _ ha.difference hb.leftLength hc.first hd.first
  · exact four_mean_one _ _ _ _ hb.difference ha.rightLength hc.first hd.first
  · exact four_mean_one _ _ _ _ hc.difference ha.rightLength hb.second hd.first
  · exact four_mean_one _ _ _ _ hd.difference ha.rightLength hb.second hc.second

end
end SlabHeat3D
