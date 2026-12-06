import SlabHeat3D.PrescribedBath
namespace SlabHeat3D
open MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal Matrix SchwartzMap InnerProductSpace ComplexConjugate Interval ContDiff
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1600000
local notation "W(" x ")" => Measure.restrict (volume : Measure ℝ) (Ioc 0 x)
local notation "H" => Lp ℂ 2 (cellLaw.prod waveLaw)
variable {ν ℓ T B : ℝ}

/-- Only the macroscopic weak vector is estimated uniformly in the board.
The constant uses the same time measure as (116). -/
def weakCost (p : 0<ν) (ℓ B : ℝ) : ℝ :=
  ‖1+timeVolterra p ℓ (ℓ*B) false‖ *
    ‖(memLp_const (μ:=W(ℓ*B)) (p:=2)
      (|responseCost ν ℓ| *Real.sqrt (ℓ*B))).toLp _‖ + ‖timeFree p ℓ B‖

variable {n M : ℕ} [NeZero M] {e : ℝ} {U : Matrix (Site n M) (Site n M) ℝ}
  {u : Fin (n+1) → ℂ} {y v : ℝ → H}

theorem weak_vector_bound (p : 0<ν) (hl : 0<ℓ) (B : ℝ)
    (a : IsSlabResponse U ν e ℓ u y v) :
    ‖parityWeakVector p ℓ B a.2.1‖ ≤ weakCost p ℓ B := by
  rw [weak_vector_volterra p hl]
  apply (norm_sub_le _ _).trans
  refine add_le_add ?_ le_rfl
  refine ((1+timeVolterra p ℓ (ℓ*B) false).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [parity_time_response_ae (ℓ*B) a.2.1,
    (memLp_const (μ:=W(ℓ*B)) (p:=2) (|responseCost ν ℓ| *Real.sqrt (ℓ*B))).coeFn_toLp,
    ae_restrict_mem measurableSet_Ioc] with t b c ht
  rw [b,c,Real.norm_eq_abs]
  have d := a.2.2.2.2.1 0 t le_rfl ht.1.le
  rw [a.1,sub_zero,sub_zero,abs_of_pos ht.1] at d
  exact (slabParity.norm_orthogonalProjection_apply_le _).trans
    (d.trans ((mul_le_mul (le_abs_self _) (Real.sqrt_le_sqrt ht.2)
      (Real.sqrt_nonneg _) (abs_nonneg _)).trans (le_abs_self _)))

private theorem pair_dist (φ ψ w : ParityTimeSpace T) :
    dist (parityTimePair φ w) (parityTimePair ψ w) ≤ ‖φ-ψ‖*‖w‖ := by
  rw [dist_eq_norm,time_pair_flip φ,time_pair_flip ψ]
  change ‖timeDual w φ-timeDual w ψ‖≤_
  rw [←map_sub,time_dual_apply,time_pair_flip]
  exact parity_pair_bound _ _

/-- The substitution in (119) changes only the left side of (116). -/
theorem weak_substitution (p : 0<ν) (hl : 0<ℓ) (B : ℝ)
    (a : IsSlabResponse U ν e ℓ u y v) (φ ψ : ParityTimeSpace (ℓ*B)) :
    dist (parityTimePair φ (parityWeakVector p ℓ B a.2.1))
      (parityTimePair ψ (parityWeakVector p ℓ B a.2.1)) ≤ ‖φ-ψ‖*weakCost p ℓ B := by
  exact (pair_dist φ ψ _).trans
    (mul_le_mul_of_nonneg_left (weak_vector_bound p hl B a) (norm_nonneg _))

end
end SlabHeat3D
