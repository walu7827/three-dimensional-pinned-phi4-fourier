import SlabHeat3D.Quartic148Middle
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "J" => SlabCoord (Site n M)
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s

open Matrix
local notation "K" => physicalHartree n M p zero_le_one a s
local notation "D" => hartreeProfile n M p zero_le_one a s

def crossGap148 (ν : ℝ) := slabGreenBound ν 1*forceStaticCost ν

include p in
theorem crossGap148_nonneg : 0≤crossGap148 ν :=
  mul_nonneg (slab_green_bound_pos p zero_le_one).le (abs_nonneg _)

/-- R10 (84) before passing to the operator norm. Keep the absolute
row sum from (58) and the weighted inverse stiffness estimate. -/
theorem cross148_row (l : S) :
    (∑ b,‖delta44 U ν ε (.inl l) b‖)≤crossGap148 ν*ε^2 := by
  have d (i : S) : 0≤D i := ((physical_hartree_self_consistent (n:=n) (M:=M)
    p zero_le_one a s).1 i).1.le
  have g (i : S) : 0≤K⁻¹ l i := physical_green_nonnegative p zero_le_one a d l i
  have u : (∑ i,K⁻¹ l i)≤slabGreenBound ν 1 := by
    refine le_trans (sum_le_sum fun i _ => ?_) (slab_green_weighted_row p zero_le_one a d l)
    exact le_mul_of_one_le_right (g i) (Real.one_le_exp (mul_nonneg
      (slab_decay_pos p zero_le_one).le (Nat.cast_nonneg _)))
  have f (i : S) : (∑ j,|forceMoment44 D ν ε i j|)≤ε*forceStaticCost ν := by
    simpa [forceStaticDifference,force_harmonic_zero p a s,forceMoment44] using
      force_static_sum p a s true i
  have h (j : S) := static44_blocks p a s l j
  rw [Fintype.sum_sum_type]
  simp only [(h _).1,(h _).2.1,norm_zero,sum_const_zero,add_zero,Complex.norm_real,
    Real.norm_eq_abs,abs_mul,abs_neg,abs_of_nonneg a,Matrix.mul_apply,of_apply,←mul_sum]
  have b : 0≤forceStaticCost ν := abs_nonneg _
  refine le_trans (mul_le_mul_of_nonneg_left ?_ a)
    (show ε*(slabGreenBound ν 1*(ε*forceStaticCost ν))≤crossGap148 ν*ε^2 by
      unfold crossGap148; exact le_of_eq (by ring))
  refine (sum_le_sum fun j _ => abs_sum_le_sum_abs _ _).trans ?_
  rw [sum_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right u (mul_nonneg a b))
  rw [sum_mul]
  refine sum_le_sum fun i _ => ?_
  simp only [abs_mul,abs_of_nonneg (g i),←mul_sum]
  exact mul_le_mul_of_nonneg_left (f i) (g i)

theorem cross148_column (l : S) :
    (∑ b,‖delta44 U ν ε b (.inl l)‖)≤crossGap148 ν*ε^2 := by
  have e (b : J) : delta44 U ν ε b (.inl l)=delta44 U ν ε (.inl l) b := by
    unfold delta44
    simp_rw [mul_comm (energyLeg 1 b _)]
  simpa only [e] using cross148_row p a s l

end
end SlabHeat3D.EulerSum
