import SlabHeat3D.WeightedSublevel
import Mathlib.Analysis.Calculus.FDeriv.Measurable
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion

open Set

def patch (b : Control) (δ : ℝ) (u : Control) : Set Direction :=
  {x | dist (u,x) (b,0)<δ}

def planarWave (z : RealTriple) (u : Control) (t : ℝ) (a : Direction → ℂ) (x : Direction) :=
  Complex.exp (((-t*planar z (u,x) : ℝ):ℂ)*I)*a x

theorem slow_measurable (f : PlanePoint → ℝ) (s : ℝ) (c : Control → Direction)
    (b : Control) (δ : ℝ) (u : Control) (w : Direction) (t L : ℝ) :
    MeasurableSet (SlowZone f s c b δ u w t L) := by
  have g : Measurable (planeGrad f s u) := by
    have i : Measurable (fun x : Direction => (u,x)) := measurable_const.prodMk measurable_id
    exact (measurable_const.mul ((measurable_fderiv_apply_const ℝ f ax).comp i)).prodMk
      (measurable_const.mul ((measurable_fderiv_apply_const ℝ f ay).comp i))
  have a : Measurable (fun x : Direction => dist (u,x) (b,0)) := by fun_prop
  have d : Measurable (fun x : Direction => ‖x-c u‖) := by fun_prop
  exact (measurableSet_lt a measurable_const).inter
    ((measurableSet_le d measurable_const).union
      ((measurableSet_le measurable_const d).inter
        (measurableSet_le (measurable_const.mul ((g.sub measurable_const).norm.pow_const 2))
          (measurable_const.mul d))))

theorem planar_wave_norm (z : RealTriple) (u : Control) (t : ℝ) (a : Direction → ℂ)
    (x : Direction) : ‖planarWave z u t a x‖=‖a x‖ := by
  rw [planarWave,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul]

/-- Removing the core and the slow-gradient part of every outer annulus
costs at most the desired two-dimensional rate, with the original sign. -/
theorem planar_remainder {z : RealTriple} {s : ℝ} {b : Control} {c : Control → Direction}
    {δ K : ℝ} (hk : 0<K)
    (area : ∀ (u : Control) (w : Direction) (t L : ℝ), 0<t → 0≤L →
      volume (SlowZone (planar z) s c b δ u w t L)≤
        ENNReal.ofReal (K*(1+L)*t^(-((2:ℝ)/3))))
    (u : Control) (w : Direction) {t L A : ℝ} (ht : 0<t) (hl : 0≤L) (ha : 0≤A)
    (a : Direction → ℂ) (bound : ∀ x ∈ patch b δ u, ‖a x‖≤A)
    (hi : IntegrableOn (planarWave z u t a) (patch b δ u)) :
    let S := SlowZone (planar z) s c b δ u w t L
    let g := planarWave z u t a
    ‖(∫ x in patch b δ u, g x)-(∫ x in patch b δ u \ S, g x)‖≤
      A*(K*(1+L)*t^(-((2:ℝ)/3))) := by
  let S := SlowZone (planar z) s c b δ u w t L
  have sub : S ⊆ patch b δ u := fun _ h => h.1
  have e := area u w t L ht hl
  have fin : volume S<⊤ := lt_of_le_of_lt e ENNReal.ofReal_lt_top
  dsimp only
  rw [setIntegral_diff (slow_measurable _ _ _ _ _ _ _ _ _) hi sub,sub_sub_cancel]
  apply (norm_setIntegral_le_of_norm_le_const fin (fun x hx =>
    (planar_wave_norm z u t a x).trans_le (bound x (sub hx)))).trans
  apply mul_le_mul_of_nonneg_left _ ha
  rw [measureReal_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top e).trans
    (le_of_eq (ENNReal.toReal_ofReal (by positivity)))

/-- The center and constants are fixed before the moving mass, all
velocities, time, gradient shift, amplitude and sublevel threshold. -/
theorem actual_corner_estimates {m : ℝ} (hm : 0<m) {v z : RealTriple} (hs : Stationary m v z)
    (hr : SmallRank m z) :
    let b : Control := (m,v)
    let s := centerScale m
    ∃ (c : Control → Direction) (δ K : ℝ), Centered (planar z) s b c ∧ 0<δ ∧ 0<K ∧
      (∀ (u : Control) (w : Direction) (t L : ℝ), 0<t → 0≤L →
        volume (SlowZone (planar z) s c b δ u w t L)≤
          ENNReal.ofReal (K*(1+L)*t^(-((2:ℝ)/3)))) ∧
      (∀ (u : Control) (w : Direction) (t L A : ℝ), 0<t → 0≤L → 0≤A →
        ∀ a : Direction → ℂ, (∀ x ∈ patch b δ u, ‖a x‖≤A) →
          IntegrableOn (planarWave z u t a) (patch b δ u) →
          let S := SlowZone (planar z) s c b δ u w t L
          let g := planarWave z u t a
          ‖(∫ x in patch b δ u, g x)-(∫ x in patch b δ u \ S, g x)‖≤
            A*(K*(1+L)*t^(-((2:ℝ)/3)))) ∧
      ∀ (u : Control) (w : Direction) (t A : ℝ), 0<t → 0≤A →
        ∀ S ⊆ outerZone (planar z) s c b δ u t, ∀ g : Direction → ℂ,
          (∀ x ∈ S, ‖g x‖≤A/(gradientCost (planar z) s c u w t x)^2) →
          ‖∫ x in S, g x‖≤4*A*(K*t^(-((2:ℝ)/3))) := by
  have h := actual_cubic_at hm hs hr
  have hn := (center_scale_pos hm).ne'
  obtain ⟨c,hc⟩ := moving_center h hn
  obtain ⟨δ,K,hd,hk,area⟩ := slow_area h hn hc
  refine ⟨c,δ,K,hc,hd,hk,area,?_,?_⟩
  · intro u w t L A ht hl ha a bound hi
    exact planar_remainder hk area u w ht hl ha a bound hi
  · intro u w t A ht ha S sub g bound
    have e := outer_weighted hk area u w ht ha sub bound
    exact (norm_integral_le_lintegral_norm g).trans
      ((ENNReal.toReal_mono ENNReal.ofReal_ne_top e).trans
        (le_of_eq (ENNReal.toReal_ofReal (by positivity))))

end Dispersion

end
end SlabHeat3D
