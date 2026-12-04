import SlabHeat3D.TransverseWeight
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion

open Set Filter

def chirp (t : ℝ) := osc t (fun q => (-1:ℝ)*q^2)

def chirpInt (t q : ℝ) := ∫ r in (-1:ℝ)..q, chirp t r

theorem chirp_cont (t : ℝ) : Continuous (chirp t) := by unfold chirp osc; fun_prop

theorem chirp_deriv (t q : ℝ) : HasDerivAt (chirpInt t) (chirp t q) q := by
  exact intervalIntegral.integral_hasDerivAt_right ((chirp_cont t).intervalIntegrable _ _)
    ((chirp_cont t).stronglyMeasurable.stronglyMeasurableAtFilter)
    (chirp_cont t).continuousAt

theorem chirp_int_cont (t : ℝ) : Continuous (chirpInt t) :=
  continuous_iff_continuousAt.mpr fun q => (chirp_deriv t q).continuousAt

theorem chirp_bound {t q : ℝ} (ht : 0<t) (hq : |q|≤1) :
    ‖chirpInt t q‖≤12*t^(-((1:ℝ)/2)) := by
  have a := (quadratic_primitive (a := -1) (b := 1) ht
    (by norm_num : 1≤|2*(-1:ℝ)|)).2 q (abs_le.mp hq)
  have k : oscRate 2 1 t=12*t^(-((1:ℝ)/2)) := by norm_num [oscRate,oscCost]
  rw [k] at a
  exact a

theorem transverse_parts {b : Control} {δ : ℝ} {w : AngularPoint → ℂ}
    (h : FiberBox b δ w) (sm : ContDiff ℝ 2 w) (u : Control) (x : Direction) (t : ℝ) :
    (∫ q : ℝ, chirp t q*w (u,q,x))= -(∫ q : ℝ, chirpInt t q*crossD w (u,q,x)) := by
  have z {g : AngularPoint → ℂ} (hg : FiberBox b δ g) (q : ℝ) (hq : 1≤|q|) :
      g (u,q,x)=0 := image_eq_zero_of_notMem_tsupport (fun a => hq.not_gt (hg.inside _ a).1)
  rw [restrict_line zero_le_one (by intro q hq; rw [z h q hq.le,mul_zero]),
      restrict_line zero_le_one (f := fun q => chirpInt t q*crossD w (u,q,x))
        (by intro q hq; dsimp only; rw [z h.cross q hq.le,mul_zero])]
  have k := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := -1) (b := 1)
    (u := fun q => w (u,q,x)) (u' := fun q => crossD w (u,q,x))
    (v := chirpInt t) (v' := chirp t)
    (fun q _ => cross_deriv sm u x q) (fun q _ => chirp_deriv t q)
    (((cross_smooth sm).continuous.comp (continuous_const.prodMk
      (continuous_id.prodMk continuous_const))).intervalIntegrable _ _)
    ((chirp_cont t).intervalIntegrable _ _)
  dsimp only at k
  rw [z h 1 (by norm_num),z h (-1) (by norm_num),zero_mul,zero_mul,sub_zero,zero_sub] at k
  simp_rw [mul_comm (chirp t _),mul_comm (chirpInt t _)]
  exact k

end Dispersion

end
end SlabHeat3D
