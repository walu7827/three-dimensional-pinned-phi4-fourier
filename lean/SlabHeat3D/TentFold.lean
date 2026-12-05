import SlabHeat3D.TentParts
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
def positiveFold (x y : ℝ → ℂ) :=
  posConvolution x y (ContinuousLinearMap.mul ℝ ℂ) volume

private theorem cut_positive {r : ℝ} (hr : 0≤r) (f : ℝ → ℂ)
    (h : ∀ s,r<s → f s=0) :
    (∫ s,f s ∂positiveTimes)=∫ s in (0:ℝ)..r,f s := by
  rw [intervalIntegral.integral_of_le hr,positiveTimes,←integral_indicator measurableSet_Ioi,
    ←integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  exact ae_of_all _ fun s => by
    by_cases p : 0<s
    · by_cases q : s≤r
      · simp [Set.indicator,p,q]
      · simp [Set.indicator,p,q,h s (lt_of_not_ge q)]
    · simp [Set.indicator,p]

def rampKernel (r : ℝ) (d e : ℝ → ℂ) (a b : ℝ) :=
  ((max 0 (r-a-b):ℝ):ℂ)*e b*d a

theorem ramp_fold {x y d e : ℝ → ℂ} (hx : ∀ s,HasDerivAt x (d s) s)
    (hy : ∀ s,HasDerivAt y (e s) s) (cd : Continuous d) (ce : Continuous e)
    (zx : x 0=0) (zy : y 0=0) (r : ℝ) :
    (∫ a, (∫ b,rampKernel r d e a b ∂positiveTimes) ∂positiveTimes)=positiveFold x y r := by
  have zero (a : ℝ) (ha : r≤a) : (∫ b,rampKernel r d e a b ∂positiveTimes)=0 := by
    rw [positiveTimes]
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with b hb
    have p : 0<b := hb
    simp [rampKernel,max_eq_left (show r-a-b≤0 by linarith)]
  rw [positiveFold,posConvolution,Set.indicator]
  split_ifs with hr
  · have p : 0<r := hr
    rw [cut_positive p.le _ (fun a h => zero a h.le)]
    change _=∫ a in (0:ℝ)..r,x a*y (r-a)
    rw [←fold_parts hx hy cd ce zx zy]
    apply intervalIntegral.integral_congr
    intro a ha
    rw [Set.uIcc_of_le p.le] at ha
    have q := sub_nonneg.mpr ha.2
    dsimp only
    rw [cut_positive q _ (fun b h => by simp [rampKernel,max_eq_left (sub_nonpos.mpr h.le)]),
      ←intervalIntegral.integral_mul_const]
    apply intervalIntegral.integral_congr
    intro b hb
    rw [Set.uIcc_of_le q] at hb
    simp [rampKernel,max_eq_right (sub_nonneg.mpr hb.2)]
  · rw [positiveTimes]
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
    exact zero a ((le_of_not_gt hr).trans (le_of_lt ha))

end
end SlabHeat3D
