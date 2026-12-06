import SlabHeat3D.ShortContraction
import SlabHeat3D.ShortContinuity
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
local notation "RM" => Matrix J J ℝ
local notation "Root" => Matrix I I ℝ
local notation "V" => slabVolume n M
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν oneSpring he hs
local notation "K" => physicalHartree n M hν oneSpring he hs
local notation "B" => barePeriodic ν n M
local notation "F" => forwardCost ν 1
local notation "L" => (1+1/ν^2)
theorem native_record_continuous (ξ : ℝ) :
    Continuous (fun u => signedContraction (nativeTwoTime U K⁻¹ u) (nativeFace U ξ)) := by
  simp_rw [native_short_cov hν he hs]
  exact short_record_continuous _ _ _

/-- The (U+U²) term of R5 (42), before the outer averages. Both
integrals here are unphased. The separate phase error uses (41) on the
original board and must be estimated before applying this result. -/
theorem short_integral_comparison (ξ : ℝ) {T : ℝ} (ht : 0≤T) :
    ‖(∫ u in (0:ℝ)..T,signedContraction (nativeTwoTime U K⁻¹ u) (nativeFace U ξ))-
      (∫ u in (0:ℝ)..T,signedContraction (periodicTwoTime ν u) (nativeFace U ξ))‖≤
      shortContractionCost ν*(T+T^2)*(ε+Real.sqrt (1/((n:ℝ)+1))) := by
  have a := native_record_continuous (n:=n) (M:=M) hν he hs ξ
  have b : Continuous (fun u => signedContraction (periodicTwoTime ν u) (nativeFace U ξ)) :=
    short_record_continuous B 0 (nativeFace U ξ)
  rw [←intervalIntegral.integral_sub (a.intervalIntegrable _ _) (b.intervalIntegrable _ _)]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C:=shortContractionCost ν*(1+T)*(ε+Real.sqrt (1/((n:ℝ)+1)))) ?_).trans_eq ?_
  · intro u hu
    rw [Set.uIoc_of_le ht] at hu
    apply (short_contraction_distance hν he hs ξ hu.1.le).trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add le_rfl hu.2)
      (short_contraction_cost_nonneg ν)) (add_nonneg he (Real.sqrt_nonneg _))
  · rw [sub_zero,abs_of_nonneg ht]
    ring

end
end SlabHeat3D
