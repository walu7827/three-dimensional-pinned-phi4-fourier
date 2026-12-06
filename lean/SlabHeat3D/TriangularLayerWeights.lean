import SlabHeat3D.UnequalWindows
import SlabHeat3D.PortTest
namespace SlabHeat3D
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set

def trianglePhase (R ξ t : ℝ) := ((1-t/R:ℝ):ℂ)*portPhase ξ t

/-- Entry zero is the arbitrary first time weight. Subsequent entries
are the triangular weights of R20 (178) with the same frequency. -/
def paperWeights (R : ℕ → ℝ) (w : ℝ → ℂ) (ξ : ℝ) (i : ℕ) (t : ℝ) :=
  if i=0 then w t*portPhase ξ t else trianglePhase (R i) ξ t

theorem triangle_phase_unit {R : ℝ} (hr : 0<R) (ξ : ℝ) :
    ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) R),‖trianglePhase R ξ t‖≤1 := by
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [trianglePhase,norm_mul,port_phase_unit,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr ((div_le_one hr).mpr ht.2))]
  exact sub_le_self _ (div_nonneg ht.1 hr.le)

theorem paper_weight_mem {R : ℕ → ℝ} {w : ℝ → ℂ} (ξ : ℝ)
    (hw : MemLp w 2 (volume.restrict (Icc (0:ℝ) (R 0)))) (i : ℕ) :
    MemLp (paperWeights R w ξ i) 2 (volume.restrict (Icc (0:ℝ) (R i))) := by
  by_cases h : i=0
  · subst i
    change MemLp (fun t => w t*portPhase ξ t) 2 _
    exact weighted_cont_mem hw (by unfold portPhase; fun_prop)
  · have c : Continuous (paperWeights R w ξ i) := by
      unfold paperWeights
      simp only [if_neg h,trianglePhase,portPhase]
      fun_prop
    rw [memLp_two_iff_integrable_sq_norm c.aestronglyMeasurable]
    exact (c.norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc

theorem paper_weight_unit {R : ℕ → ℝ} (w : ℝ → ℂ) (ξ : ℝ) {i : ℕ} (hi : 0 < i)
    (hr : 0<R i) :
    ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) (R i)),‖paperWeights R w ξ i t‖≤1 := by
  simp only [paperWeights,if_neg hi.ne']
  exact triangle_phase_unit hr ξ

theorem first_weight_sizes (R : ℕ → ℝ) (w : ℝ → ℂ) (ξ : ℝ) :
    timeSize (R 0) (paperWeights R w ξ 0)=timeSize (R 0) w ∧
    markIntegral (R 0) (paperWeights R w ξ 0)=markIntegral (R 0) w := by
  simp only [timeSize,markIntegral,paperWeights,if_true,norm_mul,port_phase_unit,mul_one,and_self]

end
end SlabHeat3D
