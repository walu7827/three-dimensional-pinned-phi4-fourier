import SlabHeat3D.RidgeOrder
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion

open Filter Set

/-- Joint regularity of the derivatives used by the interval estimate. -/
theorem moving_line_derivative {F : LinePoint → ℝ} {p : LinePoint}
    (h : ContDiffAt ℝ ⊤ F p) (n : ℕ) :
    ContDiffAt ℝ ⊤ (fun q : LinePoint => lineD n (fun t => F (q.1,t)) q.2) p := by
  induction n with
  | zero => exact h
  | succ n ih =>
    let f := fun (q : LinePoint) (s : ℝ) => lineD n (fun t => F (q.1,t)) s
    have a : ContDiffAt ℝ ⊤ (Function.uncurry f) (p,p.2) :=
      ih.comp (p,p.2) (f := fun w : LinePoint × ℝ => (w.1.1,w.2)) (by fun_prop)
    have b := ContDiffAt.fderiv (f := f) (g := Prod.snd) a (contDiffAt_snd (n := ⊤)) le_top
    exact b.clm_apply (contDiffAt_const (c := (1:ℝ)))

theorem stable_line_order {F : LinePoint → ℝ} {b : Control}
    (h : ContDiffAt ℝ ⊤ F (b,0)) {n : ℕ} (nz : lineD n (fun t => F (b,t)) 0≠0) :
    ∃ M : ℝ, 0<M ∧ ∀ᶠ p in 𝓝 ((b,0) : LinePoint),
      ContDiffAt ℝ ⊤ (fun t => F (p.1,t)) p.2 ∧
        1≤M*|lineD n (fun t => F (p.1,t)) p.2| := by
  let a := |lineD n (fun t => F (b,t)) 0|
  have p : 0<a := abs_pos.mpr nz
  have k := (moving_line_derivative h n).continuousAt.abs
  have l : ∀ᶠ q in 𝓝 ((b,0) : LinePoint), a/2 < |lineD n (fun t => F (q.1,t)) q.2| :=
    continuousAt_const.eventually_lt k (show a/2<a by linarith)
  refine ⟨(a/2)⁻¹,by positivity,?_⟩
  filter_upwards [l,h.eventually (by simp)] with q hq sm
  refine ⟨sm.comp (f := fun t => (q.1,t)) q.2 (contDiffAt_const.prodMk contDiffAt_id),?_⟩
  rw [le_inv_mul_iff₀ (by positivity : 0<a/2),mul_one]
  exact hq.le

theorem moving_second {p : AngularPoint} (hm : 0<p.1.1) (e d : RealTriple) :
    ContinuousAt (fun q : AngularPoint => second q.1.1 q.2 e d) p := by
  have a := (joint_frequency hm).continuousAt
  have nz := (wave_pos hm p.2).ne'
  have b (u) : ContinuousAt (fun q : AngularPoint => slope q.1.1 q.2 u) p := by
    apply ContinuousAt.div _ a nz
    unfold dot3 sine
    fun_prop
  apply ContinuousAt.div _ a nz
  apply ContinuousAt.sub _ ((b e).mul (b d))
  unfold bend
  fun_prop

theorem HessianPlane.stable {m : ℝ} {v z e d : RealTriple} (h : HessianPlane m z e d)
    (hm : 0<m) :
    ∀ᶠ p in 𝓝 (((m,v),z) : AngularPoint), HessianPlane p.1.1 p.2 e d := by
  have a (u r) := moving_second (p := ((m,v),z)) hm u r
  have i := (a e e).eventually_ne h.pivot
  have j := (((a e e).mul (a d d)).sub ((a e d).mul (a d e))).eventually_ne
    (sub_ne_zero.mpr h.minor)
  filter_upwards [i,j] with p hp hq
  exact ⟨hp,sub_ne_zero.mp hq⟩

end Dispersion

end
end SlabHeat3D
