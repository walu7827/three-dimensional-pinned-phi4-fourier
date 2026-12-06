import SlabHeat3D.ShortInverse
import SlabHeat3D.ShortHSPath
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
private theorem mixed_deriv (A D S : RM) (u s : ℝ) (i j : J) :
    HasDerivAt (fun r => (shortProp A (u-r)*(shortProp D r*S)) i j)
      ((shortProp A (u-s)*(D*(shortProp D s*S))) i j-
       (shortProp A (u-s)*(A*(shortProp D s*S))) i j) s := by
  have e := short_source_deriv A u s (short_prop_deriv D (S.col j) s)
  rw [mulVec_sub] at e
  exact hasDerivAt_pi.mp e i

/-- The two endpoints of the once-propagated periodic covariance
differ by at most time times the uniform HS bound on the Duhamel
integrand E_H(u-s)(A₀-A_H)C₀(s). -/
theorem short_duhamel (H D : Root) (g : I → ℝ) (hg : ∀ i,0≤g i)
    {a b : ℝ} (p : 1≤a) (r : 0≤b) (h : ShortBounds H a b) (k : ShortBounds D a b)
    {u : ℝ} (hu : 0≤u) :
    hsDistance (complexStiffness (shortCov D 0 u))
      (complexStiffness (shortProp (shortDrift H g) u*shortChart D⁻¹))≤
      u*(a*b*(a*b*a*hsDistance (complexStiffness (shortDrift D 0))
        (complexStiffness (shortDrift H g)))) := by
  let A := shortDrift H g
  let T := shortDrift D 0
  let S := shortChart D⁻¹
  have ap := zero_le_one.trans p
  have bp := mul_nonneg ap r
  have e := short_hs_path (fun s => shortProp A (u-s)*(shortProp T s*S))
    (fun s => shortProp A (u-s)*(T*(shortProp T s*S)))
    (fun s => shortProp A (u-s)*(A*(shortProp T s*S)))
    (mixed_deriv A T S u) hu (fun s hs =>
      short_sandwich _ _ _ _ bp (mul_nonneg bp ap)
        (short_flow_bound H p r h g hg (sub_nonneg.mpr hs.2))
        (short_cov_bound D p r k 0 (fun _ => le_rfl) hs.1))
  dsimp only at e
  rw [sub_self,short_prop_zero,Matrix.one_mul,sub_zero,short_prop_zero,Matrix.one_mul] at e
  exact e

theorem short_comparison (H D : Root) (g : I → ℝ) (hg : ∀ i,0≤g i)
    {a b : ℝ} (p : 1≤a) (r : 0≤b) (h : ShortBounds H a b) (k : ShortBounds D a b)
    {u : ℝ} (hu : 0≤u) :
    hsDistance (complexStiffness (shortCov H g u)) (complexStiffness (shortCov D 0 u))≤
      u*(a*b*(a*b*a*hsDistance (complexStiffness (shortDrift D 0))
        (complexStiffness (shortDrift H g))))+
      a*b*(a*(a*hsDistance (complexStiffness (shortChart H)) (complexStiffness (shortChart D)))) := by
  rw [short_distance_symm]
  refine (hs_distance_triangle _ _ _).trans (add_le_add (short_duhamel H D g hg p r h k hu) ?_)
  have ap := zero_le_one.trans p
  have bp := mul_nonneg ap r
  rw [shortCov,short_complex_mul,short_complex_mul]
  exact (hs_distance_left _ _ _ bp (matrix_pair_action bp (short_flow_bound H p r h g hg hu))).trans
    (mul_le_mul_of_nonneg_left (short_inverse_distance H D ap h k) bp)

end
end SlabHeat3D
