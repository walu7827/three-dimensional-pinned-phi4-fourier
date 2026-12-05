import SlabHeat3D.RaiseAverage
namespace SlabHeat3D
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false

open scoped Matrix
variable {n M k d l : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "V" => slabVolume n M
local notation "Mat" => Matrix (Site n M) (Site n M) ℝ
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg he hs


theorem timed_read_smul (B : Mat) (h : ℝ) (e : MarkLayout k d) (c : Fin 2 → Bool)
    (z : ℂ) (K : ComplexSlots J k) :
    timedRead B h e c (z • K)=z • timedRead B h e c K := by
  funext v
  simp only [timedRead,Pi.smul_apply,smul_eq_mul,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem timed_read_total {X : Type*} [Fintype X] (B : Mat) (h : ℝ) (e : MarkLayout k d)
    (c : Fin 2 → Bool) (K : X → ComplexSlots J k) :
    timedRead B h e c (∑ i,K i)=∑ i,timedRead B h e c (K i) := by
  funext v
  simp only [timedRead,sum_apply,mul_sum]
  exact sum_comm

theorem pair_time_smul (B : Mat) (h : ℝ) (z : ℂ) (K : ComplexSlots J k) :
    pairAtTime B h (z • K)≤‖z‖*pairAtTime B h K := by
  apply pair_at_time_le _ _ _ (mul_nonneg (norm_nonneg _) (pair_at_time_nonneg _ _ _))
  intro s p q
  rw [timed_read_smul,coeff_smul,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (timed_read_le _ _ _ _ _) (norm_nonneg _)

theorem sym_slots_pair (B : Mat) (h : ℝ) (K : ComplexSlots J k) :
    pairAtTime B h (symSlots K)≤pairAtTime B h K := by
  have hv : 0<Real.sqrt V := Real.sqrt_pos.mpr slab_volume_pos
  apply pair_at_time_le _ _ _ (pair_at_time_nonneg _ _ _)
  intro s p q
  rw [symSlots,timed_read_smul,timed_read_total,div_le_iff₀ hv]
  apply permutation_average_bound; intro σ
  rw [←div_le_iff₀ hv,←pair_time_perm B h K σ]
  exact timed_read_le _ _ _ _ _

end
end SlabHeat3D
