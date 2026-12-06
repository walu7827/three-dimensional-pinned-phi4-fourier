import SlabHeat3D.ShortIntegral
import SlabHeat3D.NativeRecordDecay
import SlabHeat3D.PeriodicRecordLimit
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
open scoped Interval
private theorem integrated_decay {a b : ℝ} (p : 0≤a) (h : a≤b) :
    (∫ t in a..b,(1+t)^(-(7/6):ℝ))≤6*(1+a)^(-(1/6):ℝ) := by
  rw [intervalIntegral.integral_comp_add_left (fun x : ℝ => x^(-(7/6):ℝ)) 1]
  rw [integral_rpow (Or.inr ⟨by norm_num,by
    rw [uIcc_of_le (by linarith : 1+a≤1+b)]
    intro k
    linarith only [k.1,p]⟩)]
  have k : 0≤(1+b)^(-(1/6):ℝ) := Real.rpow_nonneg (by linarith) _
  norm_num at k ⊢
  linarith only [k]

private theorem weighted_decay {a b C D : ℝ} (p : 0≤a) (h : a≤b)
    (c : 0≤C) (d : 0≤D) {f w : ℝ → ℂ} (cf : Continuous f) (cw : Continuous w)
    (hf : ∀ t ∈ Set.Icc a b,‖f t‖≤C*((1+t)^(-(7/6):ℝ)+(1+t)^(-(7/3):ℝ)))
    (hw : ∀ t ∈ Set.Icc a b,‖w t‖≤D) :
    ‖∫ t in a..b,w t*f t‖≤12*C*D*(1+a)^(-(1/6):ℝ) := by
  let g := fun t : ℝ => (1+t)^(-(7/6):ℝ)
  have cg : ContinuousOn g (uIcc a b) := by
    rw [uIcc_of_le h]
    exact (continuousOn_const.add continuousOn_id).rpow_const (fun t ht =>
      Or.inl (by change (1:ℝ)+t≠0; linarith only [p,ht.1]))
  have e (t) (ht : t ∈ Set.Icc a b) : ‖w t*f t‖≤(2*C*D)*g t := by
    have k : (1+t)^(-(7/3):ℝ)≤g t :=
      Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (p.trans ht.1)) (by norm_num)
    rw [norm_mul]
    exact (mul_le_mul (hw t ht) ((hf t ht).trans
      (mul_le_mul_of_nonneg_left (add_le_add (le_refl (g t)) k) c))
      (norm_nonneg _) d).trans_eq (by ring)
  refine (intervalIntegral.norm_integral_le_integral_norm h).trans
    ((intervalIntegral.integral_mono_on h ((cw.mul cf).norm.intervalIntegrable _ _)
      ((continuousOn_const.mul cg).intervalIntegrable) e).trans ?_)
  change (∫ u in a..b,(2*C*D)*g u)≤_
  rw [intervalIntegral.integral_const_mul]
  exact (mul_le_mul_of_nonneg_left (integrated_decay p h)
    (by positivity : 0≤2*C*D)).trans_eq (by ring)

private theorem phase_cost (ξ : ℝ) {u T : ℝ} (h : u ∈ Set.Icc 0 T) :
    ‖portPhase ξ u-1‖≤min 2 (|ξ| *T) := by
  apply le_min
  · apply (norm_sub_le _ _).trans
    rw [port_phase_unit,norm_one]
    norm_num
  · have a := Real.norm_exp_I_mul_ofReal_sub_one_le (x:=ξ*u)
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg h.1,mul_comm Complex.I] at a
    exact a.trans (mul_le_mul_of_nonneg_left h.2 (abs_nonneg _))

/-- Cut first and remove the short phase on the original board. The
minimum is retained for integration against the real Fejér law. -/
theorem record_time_cut {t T C : ℝ} (p : 0≤T) (h : T≤t) (c : 0≤C)
    (ξ : ℝ) {f : ℝ → ℂ} (cf : Continuous f)
    (hf : ∀ u ∈ Set.Icc 0 t,‖f u‖≤C*((1+u)^(-(7/6):ℝ)+(1+u)^(-(7/3):ℝ))) :
    ‖(∫ u in (0:ℝ)..t,portPhase ξ u*f u)-(∫ u in (0:ℝ)..T,f u)‖≤
      12*C*((1+T)^(-(1/6):ℝ)+min 2 (|ξ| *T)) := by
  have w := port_phase_cont ξ
  have a := weighted_decay p h c zero_le_one cf w
    (fun u k => hf u ⟨p.trans k.1,k.2⟩) (fun u _ => (port_phase_unit ξ u).le)
  have b := weighted_decay le_rfl p c (show 0≤min 2 (|ξ| *T) by positivity)
    cf (w.sub continuous_const) (fun u k => hf u ⟨k.1,k.2.trans h⟩)
    (fun _ k => phase_cost ξ k)
  simp only [sub_mul,one_mul,add_zero,Real.one_rpow,mul_one] at a b
  have v (a b : ℝ) : IntervalIntegrable (fun u => portPhase ξ u*f u) volume a b :=
    (w.mul cf).intervalIntegrable a b
  rw [intervalIntegral.integral_sub (v _ _) (cf.intervalIntegrable _ _)] at b
  rw [←intervalIntegral.integral_add_adjacent_intervals (v 0 T) (v T t),
    add_comm (∫ u in (0:ℝ)..T,portPhase ξ u*f u),add_sub_assoc,mul_add]
  exact (norm_add_le _ _).trans (add_le_add a b)

end
end SlabHeat3D
