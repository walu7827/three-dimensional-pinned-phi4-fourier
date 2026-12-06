import SlabHeat3D.OuterIntegral
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion

open Filter Set

def unitBump : ContDiffBump (0:ℝ) := ⟨1,2,by norm_num,by norm_num⟩
def boxCut (x : Direction) : ℂ := (unitBump x.1*unitBump x.2 : ℝ)
def cut (o : Direction) (R : ℝ) (x : Direction) := boxCut (R⁻¹ • (x-o))

theorem box_smooth (n : ℕ∞) : ContDiff ℝ n boxCut :=
  Complex.ofRealCLM.contDiff.comp
    ((unitBump.contDiff.comp contDiff_fst).mul (unitBump.contDiff.comp contDiff_snd))

theorem cut_smooth (o : Direction) (R : ℝ) (n : ℕ∞) : ContDiff ℝ n (cut o R) :=
  (box_smooth n).comp ((contDiff_id.sub contDiff_const).const_smul R⁻¹)

theorem box_bounds (x : Direction) :
    ‖boxCut x‖≤1 ∧ ‖1-boxCut x‖≤1 ∧
    (‖x‖≤1 → boxCut x=1) ∧ (2≤‖x‖ → boxCut x=0) := by
  have a : 0≤unitBump x.1*unitBump x.2 := mul_nonneg unitBump.nonneg unitBump.nonneg
  have b : unitBump x.1*unitBump x.2≤1 :=
    mul_le_one₀ unitBump.le_one unitBump.nonneg unitBump.le_one
  unfold boxCut
  refine ⟨by rwa [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg a],?_,?_,?_⟩
  · rw [←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (by linarith only [b])]
    linarith only [a]
  · intro h
    have k (v : ℝ) (e : ‖v‖≤1) : unitBump v=1 :=
      unitBump.one_of_mem_closedBall (by rw [Metric.mem_closedBall,dist_zero_right]; exact e)
    rw [k _ ((norm_fst_le x).trans h),k _ ((norm_snd_le x).trans h),one_mul,Complex.ofReal_one]
  · intro h
    have k (v : ℝ) (e : 2≤‖v‖) : unitBump v=0 :=
      unitBump.zero_of_le_dist (by rw [dist_zero_right]; exact e)
    rw [Prod.norm_def,le_max_iff] at h
    rcases h with e|e <;> simp [k _ e]

theorem cut_bounds (o : Direction) {R : ℝ} (hr : 0<R) (x : Direction) :
    ‖cut o R x‖≤1 ∧ ‖1-cut o R x‖≤1 ∧
    (‖x-o‖≤R → cut o R x=1) ∧ (2*R≤‖x-o‖ → cut o R x=0) := by
  obtain ⟨a,b,e,g⟩ := box_bounds (R⁻¹ • (x-o))
  rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hr,inv_mul_le_iff₀ hr,mul_one] at e
  rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hr,le_inv_mul_iff₀ hr,mul_comm R] at g
  exact ⟨a,b,e,g⟩

theorem cut_support (o : Direction) {R : ℝ} (hr : 0<R) :
    tsupport (cut o R) ⊆ Metric.closedBall o (2*R) ∧
    tsupport (fun x => 1-cut o R x) ⊆ {x | R≤‖x-o‖} := by
  constructor
  · apply closure_minimal _ Metric.isClosed_closedBall
    intro x hx
    rw [Metric.mem_closedBall,dist_eq_norm]
    exact le_of_not_ge fun h => hx ((cut_bounds o hr x).2.2.2 h)
  · apply closure_minimal _ (isClosed_le continuous_const (by fun_prop))
    intro x hx
    exact le_of_not_ge fun h => hx (sub_eq_zero.mpr ((cut_bounds o hr x).2.2.1 h).symm)

theorem cut_slope :
    ∃ B : ℝ, 0<B ∧ ∀ (o : Direction) (R : ℝ), 0<R → ∀ x d : Direction, coordinate d →
      ‖x-o‖*‖fderiv ℝ (cut o R) x d‖≤B := by
  have g := box_smooth 1
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0:Direction) 2).exists_bound_of_continuousOn
    (g.continuous_fderiv one_ne_zero).continuousOn
  refine ⟨2*(|M|+1),by positivity,?_⟩
  intro o R hr x d hd
  by_cases hx : x ∈ tsupport (cut o R)
  · have h := (cut_support o hr).1 hx
    rw [Metric.mem_closedBall,dist_eq_norm] at h
    let y := R⁻¹ • (x-o)
    have k : y ∈ Metric.closedBall (0:Direction) 2 := by
      rw [Metric.mem_closedBall,dist_zero_right]
      unfold y
      rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hr,inv_mul_le_iff₀ hr,mul_comm R]
      exact h
    have e : ‖d‖=1 := by rcases hd with rfl|rfl <;> simp [ex,ey,Prod.norm_def]
    have j := (g.differentiable one_ne_zero y).hasFDerivAt.comp x
      (((hasFDerivAt_id x).sub_const o).const_smul R⁻¹)
    change ‖x-o‖*‖fderiv ℝ (boxCut ∘ fun v => R⁻¹ • (v-o)) x d‖≤_
    erw [j.fderiv]
    change ‖x-o‖*‖fderiv ℝ boxCut y (R⁻¹ • d)‖≤_
    apply (mul_le_mul_of_nonneg_left ((fderiv ℝ boxCut y).le_opNorm _) (norm_nonneg _)).trans
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hr,e,mul_one]
    have b := (hM y k).trans (le_abs_self M)
    apply (mul_le_mul h (mul_le_mul_of_nonneg_right b (inv_nonneg.mpr hr.le))
      (by positivity) (by positivity)).trans
    field_simp
    linarith
  · rw [fderiv_of_notMem_tsupport ℝ hx]
    simp
    positivity

end Dispersion

end
end SlabHeat3D
