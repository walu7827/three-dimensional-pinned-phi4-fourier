import SlabHeat3D.InnerRemainder
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion

def magnify (o : Direction) (R : ℝ) (y : Direction) := o+R • y

def zoomPhase (f : PlanePoint → ℝ) (u : Control) (o : Direction) (R : ℝ) (y : Direction) :=
  f (u,magnify o R y)/R^3

def zoomIntegral (f : PlanePoint → ℝ) (u : Control) (o : Direction) (R tau : ℝ)
    (a : Direction → ℂ) :=
  ∫ y, a (magnify o R y)*boxCut y*carrier tau (zoomPhase f u o R y)

theorem plane_dilation (o : Direction) {R : ℝ} (hr : 0<R) (g : Direction → ℂ) :
    (∫ x, g x)=(R^2) • ∫ y, g (magnify o R y) := by
  have e := Measure.integral_comp_smul_of_nonneg volume (fun x => g (o+x)) R (hR := hr.le)
  have dim : Module.finrank ℝ Direction=2 := by
    simp [Direction,Module.finrank_prod]
  rw [dim,integral_add_left_eq_self] at e
  unfold magnify
  rw [e,smul_smul,mul_inv_cancel₀ (pow_ne_zero _ hr.ne'),one_smul]

theorem zoom_identity (f : PlanePoint → ℝ) (u : Control) (o : Direction)
    {R : ℝ} (hr : 0<R) (t : ℝ) (a : Direction → ℂ) :
    (∫ x, insideCut o R a x*planeCarrier f u t x)=
      R^2 • zoomIntegral f u o R (t*R^3) a := by
  rw [plane_dilation o hr,zoomIntegral]
  congr 1
  apply integral_congr_ae
  filter_upwards with y
  have e : cut o R (magnify o R y)=boxCut y := by
    rw [cut,magnify,add_sub_cancel_left,inv_smul_smul₀ hr.ne']
  have k : -(t*R^3)*(f (u,magnify o R y)/R^3)= -t*f (u,magnify o R y) := by
    field_simp
  simp only [insideCut,e,planeCarrier,carrier,zoomPhase,k]

theorem scaled_time {t R : ℝ} (ht : 0<t) (hr : coreRadius t<R) :
    1<t*R^3 ∧ R^2*(t*R^3)^(-((2:ℝ)/3))=t^(-((2:ℝ)/3)) := by
  have hp := (core_scale ht).1.trans hr
  constructor
  · rw [←core_cube ht]
    exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hr (core_scale ht).1.le (by norm_num)) ht
  · rw [Real.mul_rpow ht.le (pow_nonneg hp.le _),←Real.rpow_natCast R 3,
      ←Real.rpow_mul hp.le]
    rw [show (↑(3:ℕ):ℝ)* -((2:ℝ)/3)= -(↑(2:ℕ):ℝ) by norm_num,
      Real.rpow_neg hp.le,Real.rpow_natCast]
    field_simp

theorem inner_scaled {f : PlanePoint → ℝ} {s : ℝ} {c : Control → Direction}
    {u : Control} {t : ℝ} (ht : 0<t) (a : Direction → ℂ)
    (h : coreRadius t < innerRadius f s c u) :
    let R := innerRadius f s c u
    1<t*R^3 ∧
    innerRemainder f s c u t a=R^2 • zoomIntegral f u (c u) R (t*R^3) a ∧
    R^2*(t*R^3)^(-((2:ℝ)/3))=t^(-((2:ℝ)/3)) := by
  exact ⟨(scaled_time ht h).1,by rw [innerRemainder,if_neg h.not_ge]
                                 exact zoom_identity _ _ _ ((core_scale ht).1.trans h) _ _,
    (scaled_time ht h).2⟩

end Dispersion

end
end SlabHeat3D
