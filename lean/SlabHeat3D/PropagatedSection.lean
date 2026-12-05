import SlabHeat3D.DensityFubini
import SlabHeat3D.AppellReadMap
namespace SlabHeat3D
open Finset MeasureTheory Set
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Interval Topology NNReal ComplexConjugate
open Filter
variable {n M k : ℕ} [NeZero M] {ν g ε : ℝ}
    (hν : 0<ν) (hg : 0≤g) (he : 0≤ε) (hn : 0<n) (hs : 3*ε<ν^4)
local notation "J" => SlabCoord (Site n M)
local notation "Mat" => Matrix (Site n M) (Site n M) ℝ
variable {T : ℝ}
local notation "μ₀" => volume.restrict (Icc (0:ℝ) T)

theorem propagated_section (B : Mat) (N : ℝ) {w : ℝ → ℂ} (hw : MemLp w 2 μ₀)
    (L : ℝ → ComplexSlots J k →ₗ[ℂ] ℂ) (x : ℝ → ComplexSlots J k)
    (i : ∀ v u,Integrable (fun η => L η (Pi.single v 1)*x η u)) :
    DensitySection T w (fun η t => portPhase (η/N) t*L η (propagateSlots B t (x η))) := by
  classical
  let a := fun (v u : Fin k → J) t => (tensorEntry (coefficientEntry B t) v u:ℂ)
  let g := fun (v u : Fin k → J) η => L η (Pi.single v 1)*x η u
  have e (η t) : portPhase (η/N) t*L η (propagateSlots B t (x η))=
      ∑ v,∑ u,a v u t*(portPhase (η/N) t*g v u η) := by
    rw [linear_coordinates]
    simp only [propagateSlots,mul_sum]
    apply sum_congr rfl; intro v _
    apply sum_congr rfl; intro u _
    unfold a g; ring
  simp_rw [e]
  apply density_section_sum; intro v _
  apply density_section_sum; intro u _
  apply density_section_phase N hw _ (i v u)
  have c := coefficient_cont B
  unfold a tensorEntry
  fun_prop

theorem layer_functional (B : Mat) {w : ℝ → ℂ} (hw : MemLp w 2 μ₀)
    (L : ComplexSlots J k →ₗ[ℂ] ℂ) (x : ComplexSlots J k) :
    L (layerIntegral B T w x)=∫ t,w t*L (propagateSlots B t x) ∂μ₀ := by
  classical
  rw [linear_coordinates]
  simp_rw [layer_apply B hw,fun t => linear_coordinates L (propagateSlots B t x),mul_sum,
    ←integral_const_mul]
  rw [integral_finset_sum]
  · apply sum_congr rfl; intro v _
    apply integral_congr_ae; filter_upwards with t
    exact mul_left_comm _ _ _
  · intro v _
    exact (weighted_cont_mem hw (continuous_const.mul
      (propagate_continuous B x v))).integrable (by norm_num)

end
end SlabHeat3D
