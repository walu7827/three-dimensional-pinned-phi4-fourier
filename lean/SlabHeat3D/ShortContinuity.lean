import SlabHeat3D.ShortComparison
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
theorem short_cov_continuous (H : Root) (g : I → ℝ) (i j : J) :
    Continuous (fun t => complexStiffness (shortCov H g t) i j) := by
  let A := shortDrift H g
  have c : Continuous (fun t => shortProp A t *ᵥ (shortChart H⁻¹).col j) :=
    continuous_iff_continuousAt.mpr fun t => (short_prop_deriv _ _ t).continuousAt
  exact Complex.continuous_ofReal.comp ((continuous_apply i).comp c)

theorem short_record_continuous (H : Root) (g : I → ℝ) (P : Mat) :
    Continuous (fun t => signedContraction (complexStiffness (shortCov H g t)) P) := by
  have b (s r : Bool) (z : I × I) : Continuous (fun t =>
      recordBracket (complexStiffness (shortCov H g t)) P s r z) := by
    simp_rw [record_bracket_entry]
    exact continuous_finset_sum _ fun _ _ => continuous_finset_sum _ fun _ _ =>
      (continuous_const.mul (short_cov_continuous H g _ _)).mul continuous_const
  let R := fun t => recordBracket (complexStiffness (shortCov H g t)) P
  have a (s r v w : Bool) : Continuous (fun t =>
      fourMean (R t false false) (R t false false) (R t s r) (R t v w)) := by
    unfold fourMean
    apply Continuous.div_const
    exact continuous_finset_sum _ fun z _ =>
      (((b false false z).mul (b false false z)).mul (b s r z)).mul (b v w z)
  exact (continuous_const.mul (a false false true true)).add
    (continuous_const.mul (a false true true false))

end
end SlabHeat3D
