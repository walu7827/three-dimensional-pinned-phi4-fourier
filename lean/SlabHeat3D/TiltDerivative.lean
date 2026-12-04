import SlabHeat3D.GaussianReadings
import SlabHeat3D.SecondDirection
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open ProbabilityTheory Filter Set
open scoped ENNReal NNReal
variable {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [AddCommGroup E] [Module ℝ E]

namespace GaussianReadings
variable (G : GaussianReadings μ E)

theorem tilt_line_derivative {f : Ω → ℝ} (hf : AllPowers μ f) (v a : E) (t : ℝ) :
    HasDerivAt (fun s => G.tilt f (v+s • a))
      (G.tilt (fun w => G.read a w*f w) (v+t • a)) t := by
  let F := fun (s : ℝ) w => f w*Real.exp (G.read (v+s • a) w)
  let D := fun (s : ℝ) w => G.read a w*f w*Real.exp (G.read (v+s • a) w)
  have i (s : ℝ) : Integrable (F s) μ := G.weighted_integrable hf _
  have j (s : ℝ) : Integrable (D s) μ := G.weighted_integrable ((G.powers a).mul hf) _
  have d (w : Ω) (s : ℝ) : HasDerivAt (fun r => F r w) (D s w) s := by
    simp only [F,D,map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    exact (((((hasDerivAt_id' s).mul_const (G.read a w)).const_add
      (G.read v w)).exp).const_mul (f w)).congr_deriv (by ring)
  have bound (w : Ω) (s : ℝ) (h : s ∈ Ioo (t-1) (t+1)) :
      ‖D s w‖≤‖D (t-1) w‖+‖D (t+1) w‖ := by
    have m {x y : ℝ} (hxy : x*G.read a w≤y*G.read a w) : ‖D x w‖≤‖D y w‖ := by
      simp only [D,map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
        norm_mul,Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (add_le_add_right hxy _))
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    rcases le_total 0 (G.read a w) with p|p
    · exact (m (mul_le_mul_of_nonneg_right h.2.le p)).trans (le_add_of_nonneg_left (norm_nonneg _))
    · exact (m (mul_le_mul_of_nonpos_right h.1.le p)).trans (le_add_of_nonneg_right (norm_nonneg _))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := D) (Ioo_mem_nhds (by linarith : t-1<t) (by linarith : t<t+1))
    (Eventually.of_forall fun s => (i s).aestronglyMeasurable) (i t)
    (j t).aestronglyMeasurable (ae_of_all _ bound)
    ((j (t-1)).norm.add (j (t+1)).norm) (ae_of_all _ fun w s _ => d w s)).2

theorem tilt_second {f : Ω → ℝ} (hf : AllPowers μ f) (v a : E) :
    SecondDirection (fun t => G.tilt f (v+t • a))
      (G.tilt (fun w => G.read a w*f w) v)
      (G.tilt (fun w => G.read a w*(G.read a w*f w)) v) := by
  refine ⟨_,G.tilt_line_derivative hf v a,by simp,?_⟩
  simpa only [zero_smul,add_zero] using
    G.tilt_line_derivative ((G.powers a).mul hf) v a 0

theorem partition_second (v a : E) :
    let Z := Real.exp (G.pair v v/2)
    SecondDirection (fun t => Real.exp (G.pair (v+t • a) (v+t • a)/2))
      (Z*G.pair a v) (Z*(G.pair a v^2+G.pair a a)) := by
  intro Z
  have d (t : ℝ) : HasDerivAt (fun s => G.pair (v+s • a) (v+s • a)/2)
      (G.pair a v+t*G.pair a a) t := by
    have e (s : ℝ) : G.pair (v+s • a) (v+s • a)=
        G.pair v v+s*G.pair v a+s*(G.pair a v+s*G.pair a a) := by
      rw [pair_line,pair_comm _ (v+s • a) v,pair_comm _ (v+s • a) a,pair_line,pair_line]
    simp_rw [e]
    have h := hasDerivAt_id' t
    apply ((((h.mul_const (G.pair v a)).const_add (G.pair v v)).add
      (h.mul ((h.mul_const (G.pair a a)).const_add (G.pair a v)))).div_const 2).congr_deriv
    rw [pair_comm _ v a]
    ring
  have b : SecondDirection (fun t => G.pair (v+t • a) (v+t • a)/2) (G.pair a v) (G.pair a a) :=
    ⟨_,d,by simp,by simpa using ((hasDerivAt_id' (0:ℝ)).mul_const (G.pair a a)).const_add (G.pair a v)⟩
  simpa only [Z,zero_smul,add_zero] using b.exp

end GaussianReadings


end
end SlabHeat3D
