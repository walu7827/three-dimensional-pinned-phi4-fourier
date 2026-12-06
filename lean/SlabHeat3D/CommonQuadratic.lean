import SlabHeat3D.QuadraticTail
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion

open Set

def fresnel (t H r : ℝ) := ∫ y in (-r)..r, osc t (parabola H) y

theorem fresnel_size {t M H r : ℝ} (ht : 0<t) (hm : 0<M) (hh : 1≤M*|H|) (hr : 0≤r) :
    ‖fresnel t H r‖≤oscRate 2 M t := by
  have k := scaled_primitive (a := -r) (b := r) (k := 2) le_rfl hm ht
    (fun y _ => parabola_smooth H y) (fun y _ => by
      change 1≤M*|deriv (deriv (parabola H)) y|
      rwa [parabola_second])
  exact k.2 r ⟨by linarith,le_rfl⟩

theorem fresnel_tail {t M H r R : ℝ} (ht : 0<t) (hm : 0<M) (hh : 1≤M*|H|)
    (hr : 0<r) (le : r≤R) :
    ‖fresnel t H R-fresnel t H r‖≤8*M/(t*r) := by
  let w := osc t (parabola H)
  have c : Continuous w := continuous_iff_continuousAt.mpr
    (fun x => (osc_deriv (parabola_smooth H x) t).continuousAt)
  have a := quadratic_tail ht hm hh (Or.inl ⟨hr.le,le⟩)
  have b := quadratic_tail ht hm hh (Or.inr ⟨neg_le_neg le,neg_nonpos.mpr hr.le⟩)
  rw [abs_of_pos hr,intervalIntegral.integral_symm,norm_neg] at a
  rw [abs_neg,abs_of_pos hr] at b
  have eq : fresnel t H R-fresnel t H r=(∫ y in (-R)..(-r), w y)+(∫ y in r..R, w y) := by
    have i := intervalIntegral.integral_add_adjacent_intervals
      (c.intervalIntegrable (-R) (-r) (μ := volume)) (c.intervalIntegrable (-r) r)
    have j := intervalIntegral.integral_add_adjacent_intervals
      (c.intervalIntegrable (-R) r (μ := volume)) (c.intervalIntegrable r R)
    change (∫ y in (-R)..R, w y)-(∫ y in (-r)..r, w y)=_
    rw [←j,←i]
    ring
  rw [eq]
  apply (norm_add_le _ _).trans
  rw [le_div_iff₀ (mul_pos ht hr)]
  unfold w
  linarith only [a,b]

theorem fresnel_scale {H K p : ℝ} (hp : 0<p) (eq : K*p^2=H) (t r : ℝ) :
    fresnel t H r=(p⁻¹:ℝ) • fresnel t K (p*r) := by
  have a : osc t (parabola H)=fun x => osc t (parabola K) (p*x) := by
    funext x
    unfold osc parabola
    rw [←eq]
    congr 3
    ring
  unfold fresnel
  rw [a,intervalIntegral.integral_comp_mul_left _ hp.ne',mul_neg]

theorem common_quadratic {t M H K r p : ℝ} (ht : 0<t) (hm : 0<M) (hk : 1≤M*|K|)
    (hr : 0<r) (hp : 1≤p) (eq : K*p^2=H) :
    ‖fresnel t H r-(p⁻¹:ℝ) • fresnel t K r‖≤8*M/(t*r) := by
  have pos : 0<p := by linarith
  rw [fresnel_scale pos eq,←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr pos)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hp)).trans
    (fresnel_tail ht hm hk hr (le_mul_of_one_le_left hr.le hp))

end Dispersion

end
end SlabHeat3D
