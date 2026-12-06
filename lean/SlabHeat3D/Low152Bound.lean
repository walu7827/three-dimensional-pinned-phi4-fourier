import SlabHeat3D.Low152Linear
import SlabHeat3D.Low152Size
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
open Matrix

def lowCost152 (ν B : ℝ) := Real.sqrt B*(3*Real.sqrt (returnStaticCost ν))

theorem lowValue152_bound (hn : 0<n) {B : ℝ} (hb : 0≤B) (ξ : ℝ) (A : J → J → ℂ) :
    ‖lowValue152 p a s (B*n) ξ A‖≤lowCost152 ν B*
      (ε*siteRMS44 (forceDiagonal U (testQ152 p a s (Matrix.of A) (B*n) ξ))) := by
  let d := forceDiagonal U (testQ152 p a s (Matrix.of A) (B*n) ξ)
  have t : B*n/((n:ℝ)+1)≤B := by
    rw [div_le_iff₀ (by positivity : 0<(n:ℝ)+1)]
    linarith
  have e : siteRMS44 (fun i => -3*d i)=3*siteRMS44 d := by
    unfold siteRMS44
    rw [length_mul]
    norm_num
    ring
  have r := diagonal152_source p a s hn (fun i => -3*d i) (by positivity : 0≤B*n) ξ
  rw [e] at r
  have k : 0≤siteRMS44 d := mul_nonneg (by positivity) (coeff_nonneg _)
  rw [lowValue152,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg a]
  refine (mul_le_mul_of_nonneg_left r a).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt t)
    (by positivity : 0≤3*siteRMS44 d*Real.sqrt (returnStaticCost ν))) a).trans_eq ?_
  change _=lowCost152 ν B*(ε*siteRMS44 d)
  unfold lowCost152
  ring

theorem lowValue152_small (hn : 0<n) {B : ℝ} (hb : 0≤B) (ξ : ℝ) (A : J → J → ℂ) :
    ‖lowValue152 p a s (B*n) ξ A‖≤lowCost152 ν B*(1+1/ν)^4*
      (ε*size44 (generator152 U (odd152 (rawQ152 p a s (Matrix.of A) (B*n) ξ)))) := by
  have k : 0≤lowCost152 ν B := by unfold lowCost152; positivity
  refine (lowValue152_bound p a s hn hb ξ A).trans ?_
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (diagonal152_size p a s _) a) k).trans_eq (by ring)

def lowDom152 (ν B d D : ℝ) := lowCost152 ν B*(forceCost152 ν B d D*(1/ν))

/-- Uniform frequency bound from the original operator estimate on Q. -/
theorem lowValue152_dom (hn : 0<n) (hp : 0<ε) {A : J → J → ℂ} {B d D : ℝ}
    (hb : 0≤B) (k : 0≤d) (h : PairBound A d) (m : (n:ℝ)*ε^2≤D) (ξ : ℝ) :
    ‖lowValue152 p a s (B*n) ξ A‖≤lowDom152 ν B d D := by
  let L := 6*((B*n-0)*(cost152 ν d*ε))
  have c := cost152_nonneg ν d
  have u : 0≤L := by unfold L; rw [sub_zero]; positivity
  have b : PairBound (rawQ152 p a s (Matrix.of A) (B*n) ξ) L :=
    collect152_bound _ (fun v w y z =>
      (q152_bounds p a s hp (A:=Matrix.of A) k h le_rfl (by positivity : 0≤B*n) v w y z ξ).1)
  refine (lowValue152_bound p a s hn hb ξ A).trans
    (mul_le_mul_of_nonneg_left ?_ (by unfold lowCost152; positivity : 0≤lowCost152 ν B))
  have r := hessian152_bound p a s u b
  have j : 0≤(1+1/ν)*(L+L)*(1+1/ν) := by positivity
  refine (mul_le_mul_of_nonneg_left (site44_sup (mul_nonneg j (by positivity : 0≤1/ν)) ?_) a).trans ?_
  swap
  · refine le_trans (b:=forceCost152 ν B d ((n:ℝ)*ε^2)*(1/ν)) (le_of_eq ?_) ?_
    · unfold L forceCost152
      ring
    · unfold forceCost152
      gcongr
  intro i
  unfold testQ152 wick152 fourthWick
  rw [force_diagonal_read p a s (symmetric152 p a s _)]
  exact (force_site_bounds p a s j r i).1

end
end SlabHeat3D.EulerSum
