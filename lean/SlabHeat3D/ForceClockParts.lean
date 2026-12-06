import SlabHeat3D.ForceDiagonal
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open scoped Interval ContDiff FourierTransform

/-- Apply R13 §3 with both clock endpoints. The half-line version
below uses the zero initial value and integrability at infinity. -/
theorem force_clock_deriv {x d : ℝ → ℂ} (h : ∀ t,HasDerivAt x (-2*d t) t) (ξ t : ℝ) :
    HasDerivAt (fun s => portPhase ξ s*x s)
      (((ξ:ℂ)*Complex.I)*(portPhase ξ t*x t)-2*(portPhase ξ t*d t)) t := by
  apply ((port_phase_deriv ξ t).mul (h t)).congr_deriv
  ring

theorem force_clock_finite {x d : ℝ → ℂ} (h : ∀ t,HasDerivAt x (-2*d t) t)
    (cd : Continuous d) {T : ℝ} (ht : 0≤T) (ξ : ℝ) :
    2*(∫ s in Ioc 0 T,portPhase ξ s*d s)=
      x 0-portPhase ξ T*x T+((ξ:ℂ)*Complex.I)*(∫ s in Ioc 0 T,portPhase ξ s*x s) := by
  have cx := continuous_iff_continuousAt.mpr (fun t => (h t).continuousAt)
  have a : Continuous (fun t => ((ξ:ℂ)*Complex.I)*(portPhase ξ t*x t)) := ((phase_cont ξ).mul cx).const_mul ((ξ:ℂ)*Complex.I)
  have b : Continuous (fun t => (2:ℂ)*(portPhase ξ t*d t)) := ((phase_cont ξ).mul cd).const_mul (2:ℂ)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=T)
    (fun t _ => force_clock_deriv h ξ t) ((a.sub b).intervalIntegrable _ _)
  rw [intervalIntegral.integral_of_le ht,integral_sub a.integrableOn_Ioc b.integrableOn_Ioc,
    integral_const_mul,integral_const_mul,show portPhase ξ 0=1 by simp [portPhase] ] at e
  linear_combination -e

theorem force_clock_infinite {x d : ℝ → ℂ} (h : ∀ t,HasDerivAt x (-2*d t) t)
    (z : x 0=0) (m : IntegrableOn x (Ioi 0)) (ξ : ℝ)
    (a : IntegrableOn (fun t => portPhase ξ t*d t) (Ioi 0)) :
    2*(∫ t in Ioi 0,portPhase ξ t*d t)=
      ((ξ:ℂ)*Complex.I)*(∫ t in Ioi 0,portPhase ξ t*x t) := by
  have b : IntegrableOn (fun t => portPhase ξ t*x t) (Ioi 0) :=
    m.bdd_mul (phase_cont ξ).aestronglyMeasurable (c:=1)
      (ae_of_all _ fun t => (port_phase_unit ξ t).le)
  have p := b.const_mul ((ξ:ℂ)*Complex.I)
  have q := a.const_mul (2:ℂ)
  have l := tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi
    (fun t _ => force_clock_deriv h ξ t) (p.sub q) b
  have e := integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ => force_clock_deriv h ξ t) (p.sub q) l
  rw [integral_sub p q,integral_const_mul,integral_const_mul,z] at e
  linear_combination -e

theorem force_phase_mass (x : ℝ → ℂ) (s : Set ℝ) (ξ : ℝ) :
    ‖∫ t in s,portPhase ξ t*x t‖≤∫ t in s,‖x t‖ := by
  simpa only [norm_mul,port_phase_unit,one_mul] using
    norm_integral_le_integral_norm (μ:=volume.restrict s) (fun t => portPhase ξ t*x t)

theorem force_min_bound {x a b r : ℝ} (ha : 0≤a) (hb : 0≤b) (hr : 0≤r)
    (p : x≤a) (q : x≤b*r) : x≤(a+b)*min 1 r := by
  rcases le_total 1 r with h|h
  · rw [min_eq_left h,mul_one]
    linarith
  · rw [min_eq_right h]
    exact q.trans (mul_le_mul_of_nonneg_right (by linarith) hr)

end
end SlabHeat3D
