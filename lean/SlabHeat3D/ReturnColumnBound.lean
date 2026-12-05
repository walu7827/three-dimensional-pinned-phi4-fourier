import SlabHeat3D.ReturnDiagonal
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open scoped Interval ContDiff
open scoped Matrix
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4) (hn : 0<n)
local notation "unitSpring" => (zero_le_one : (0:ℝ)≤1)
local notation "W" => hartreeEnergyRoot n M hν unitSpring he hs
local notation "Root" => Matrix I I ℝ
open ProbabilityTheory

theorem return_cross_column_bound {d : I → ℂ} {m : ℝ} (hm : 0≤m) (hd : ∀ i,‖d i‖≤m)
    (v w : I → ℝ) :
    ‖(18:ℂ)*∑ i,d i*(v i:ℂ)*w i‖≤18*m*legLength v*legLength w := by
  have b : (∑ i,|v i| * |w i|)≤legLength v*legLength w := by
    simpa only [legLength,legMass,sq_abs] using
      Real.sum_mul_le_sqrt_mul_sqrt univ (fun i => |v i|) (fun i => |w i|)
  have a : ‖∑ i,d i*(v i:ℂ)*w i‖≤m*(legLength v*legLength w) := by
    apply (norm_sum_le _ _).trans
    refine le_trans ?_ (mul_le_mul_of_nonneg_left b hm)
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,←mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hd i) (abs_nonneg _)) (abs_nonneg _)
  rw [norm_mul,show ‖(18:ℂ)‖=(18:ℝ) by norm_num]
  exact (mul_le_mul_of_nonneg_left a (by norm_num : (0:ℝ)≤18)).trans_eq (by ring)

/-- The primitive used at the two time endpoints, with the -2
convention of force_clock_finite. -/
def returnPrimitive (U : Root) (d : I → ℂ) (l : I) (t : ℝ) :=
  -3*forcePair (transportedHessian U (returnInputMatrix U d) t)
    (energyTestRow U (siteTestRow l)) (energyTestRow U (siteTestRow l))

theorem return_primitive_deriv (d : I → ℂ) (l : I) (t : ℝ) :
    HasDerivAt (returnPrimitive W d l) (-2*returnRate W d l t) t := by
  apply ((force_bulk_deriv hν he hs (return_site_sym W (fun i => -3*d i)) l t).const_mul
    (-3:ℂ)).congr_deriv
  unfold returnRate returnInputMatrix
  ring

theorem return_time_bounds {d : I → ℂ} {m : ℝ} (hm : 0≤m) (hd : ∀ i,‖d i‖≤m)
    (l : I) {t : ℝ} (ht : 0≤t) :
    ‖returnRate W d l t‖≤18*m*(1/ν)*(1/ν^2) ∧
    ‖returnPrimitive W d l t‖≤18*m*(1/ν^2)*(1/ν^2) := by
  obtain ⟨a,b⟩ := return_column_mass hν he hs ht l
  have v : legLength (fun i => returnPosition W t i l)≤1/ν^2 :=
    Real.sqrt_le_iff.mpr ⟨by positivity,a⟩
  have w : legLength (fun i => qpLeg W t i l)≤1/ν :=
    Real.sqrt_le_iff.mpr ⟨by positivity,by simpa only [div_pow,one_pow] using b⟩
  have r : returnPrimitive W d l t=
      18*∑ i,d i*(returnPosition W t i l:ℂ)*returnPosition W t i l := by
    rw [returnPrimitive,force_pair_transport,returnInputMatrix,return_site_matrix_pair]
    simp_rw [return_position_value,mul_sum]
    exact sum_congr rfl fun i _ => by ring
  rw [return_rate_value,r]
  constructor
  · refine (return_cross_column_bound hm hd _ _).trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_left w (by positivity)) v
      (Real.sqrt_nonneg _) (by positivity)
  · refine (return_cross_column_bound hm hd _ _).trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_left v (by positivity)) v
      (Real.sqrt_nonneg _) (by positivity)

end
end SlabHeat3D
