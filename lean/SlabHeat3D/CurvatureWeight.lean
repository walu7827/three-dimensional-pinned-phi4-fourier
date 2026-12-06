import SlabHeat3D.CommonQuadratic
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion

open Set

theorem signed_multiplier {a b M : ℝ} {H : ℝ → ℝ} (hab : a≤b) (hm : 0<M)
    (c : ContinuousOn H (Icc a b)) (l : ∀ x ∈ Icc a b, 1≤M*|H x|) :
    ∃ m : ℝ, |m|=M ∧ ∀ x ∈ Icc a b, 1≤m*H x := by
  have nz (x) (hx : x ∈ Icc a b) : H x≠0 := by
    intro eq
    have k := l x hx
    norm_num [eq] at k
  have ha := Set.left_mem_Icc.mpr hab
  rcases le_total 0 (H a) with p|p
  · refine ⟨M,abs_of_pos hm,fun x hx => ?_⟩
    have v : 0≤H x := by
      by_contra! w
      obtain ⟨z,hz,e⟩ := isPreconnected_Icc.intermediate_value hx ha c
        (show (0:ℝ) ∈ Icc (H x) (H a) from ⟨w.le,p⟩)
      exact nz z hz e
    simpa only [abs_of_nonneg v] using l x hx
  · refine ⟨-M,by simp [abs_of_pos hm],fun x hx => ?_⟩
    have v : H x≤0 := by
      by_contra! w
      obtain ⟨z,hz,e⟩ := isPreconnected_Icc.intermediate_value ha hx c
        (show (0:ℝ) ∈ Icc (H a) (H x) from ⟨p,w.le⟩)
      exact nz z hz e
    simpa only [abs_of_nonpos v,mul_neg,neg_mul] using l x hx

def curvatureWeight (m : ℝ) (H : ℝ → ℝ) (w : ℝ → ℂ) (x : ℝ) :=
  (((Real.sqrt (m*H x))⁻¹:ℝ):ℂ)*w x

theorem curvature_weight_bound {m M A C D x : ℝ} {H : ℝ → ℝ} {w : ℝ → ℂ}
    (hm : |m|=M) (h : 1≤m*H x) (sh : ContDiffAt ℝ ⊤ H x)
    (sw : ContDiffAt ℝ 1 w x) (a : ‖w x‖≤A) (c : ‖deriv w x‖≤C) (d : |deriv H x|≤D) :
    ContDiffAt ℝ 1 (curvatureWeight m H w) x ∧ ‖curvatureWeight m H w x‖≤A ∧
    ‖deriv (curvatureWeight m H w) x‖≤C+M*D*A := by
  let p := Real.sqrt (m*H x)
  have hp : 1≤p := Real.one_le_sqrt.mpr h
  have pos : 0<p := by linarith
  have ne : m*H x≠0 := by linarith
  have i : |p⁻¹|≤1 := by rw [abs_of_pos (inv_pos.mpr pos)]; exact inv_le_one_of_one_le₀ hp
  have b : |-(m*deriv H x/(2*p))/p^2|≤M*D := by
    rw [abs_div,abs_neg,abs_div,abs_mul,hm,abs_of_pos (by positivity : 0<2*p),
      abs_of_pos (by positivity : 0<p^2)]
    have u : 0≤M := hm ▸ abs_nonneg m
    apply le_trans (div_le_self (by positivity) (one_le_pow₀ hp))
    exact (div_le_self (by positivity) (by linarith : 1≤2*p)).trans
      (mul_le_mul_of_nonneg_left d u)
  have v : ContDiffAt ℝ 1 (fun y => (Real.sqrt (m*H y))⁻¹) x :=
    ((contDiffAt_const.mul (sh.of_le le_top)).sqrt ne).inv pos.ne'
  refine ⟨((Complex.ofRealCLM.contDiff.contDiffAt).comp x v).mul sw,?_,?_⟩
  · rw [curvatureWeight,norm_mul,norm_real,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) i).trans a
  · have k := (((((sh.differentiableAt (by simp)).hasDerivAt.const_mul m).sqrt ne).inv
      pos.ne').ofReal_comp.mul (sw.differentiableAt (by simp)).hasDerivAt).deriv
    refine le_trans (le_of_eq (congrArg norm k)) ?_
    apply (norm_add_le _ _).trans
    simp only [norm_mul,norm_real,Real.norm_eq_abs,Pi.inv_apply]
    rw [add_comm]
    exact add_le_add ((mul_le_of_le_one_left (norm_nonneg _) i).trans c)
      (mul_le_mul b a (norm_nonneg _) ((abs_nonneg _).trans b))

end Dispersion

end
end SlabHeat3D
