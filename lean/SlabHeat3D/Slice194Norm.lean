import SlabHeat3D.Proj194Result
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Filter
open scoped Matrix Topology ComplexConjugate
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192

variable {n M : ℕ} [NeZero M] {l : ℕ}
local notation "V" => slabVolume n M
local notation "X" => ComplexSlots (SlabCoord (Site n M)) (l+1)
local notation "Y" => ComplexSlots (SlabCoord (Site n M)) l
open Fin.CommRing

variable {ι : Type*} [Fintype ι]

/-- Euclidean norm over the retained derivative coordinate. -/
def stack194 (f : ι → ℝ) := ‖WithLp.toLp 2 f‖

theorem stack_pos194 (f : ι → ℝ) : 0≤stack194 f := norm_nonneg _

theorem stack_sq194 (f : ι → ℝ) : stack194 f^2=∑ i,f i^2 := by
  simp [stack194,EuclideanSpace.norm_sq_eq]

theorem stack_mono194 {f g : ι → ℝ} (hp : ∀ i,0≤f i) (h : ∀ i,f i≤g i) :
    stack194 f≤stack194 g := by
  apply (sq_le_sq₀ (stack_pos194 _) (stack_pos194 _)).mp
  rw [stack_sq194,stack_sq194]
  exact sum_le_sum fun i _ => pow_le_pow_left₀ (hp i) (h i) 2

theorem stack_mul194 {r : ℝ} (hr : 0≤r) (f : ι → ℝ) :
    stack194 (fun i => r*f i)=r*stack194 f := by
  apply (sq_eq_sq₀ (stack_pos194 _) (mul_nonneg hr (stack_pos194 _))).mp
  simp only [stack_sq194,mul_pow,mul_sum]

theorem stack_add194 (f g : ι → ℝ) :
    stack194 (fun i => f i+g i)≤stack194 f+stack194 g :=
  norm_add_le (WithLp.toLp 2 f) (WithLp.toLp 2 g)

theorem stack_sum194 {α : Type*} (t : Finset α) (f : α → ι → ℝ) :
    stack194 (fun i => ∑ x ∈ t,f x i)≤∑ x ∈ t,stack194 (f x) := by
  rw [show (fun i => ∑ x ∈ t,f x i)=∑ x ∈ t,f x by funext i; rw [sum_apply]]
  unfold stack194
  rw [WithLp.toLp_sum]
  exact norm_sum_le _ _

theorem stack_layer194 (f : ι → Y) :
    stack194 (fun i => layerSize (f i))^2=(∑ i,cMass (f i))/V := by
  rw [stack_sq194]
  simp only [layerSize,div_pow,c_length_sq,Real.sq_sqrt slab_volume_pos.le,sum_div]

theorem stack_head194 (K : X) :
    stack194 (fun i => layerSize (headSlices K i))=layerSize K := by
  apply (sq_eq_sq₀ (stack_pos194 _) (layer_size_nonneg _)).mp
  rw [stack_layer194,layerSize,div_pow,c_length_sq,Real.sq_sqrt slab_volume_pos.le]
  exact congrArg (· / V) (slot_sum_head (fun y => ‖K y‖^2)).symm

end
end SlabHeat3D.EulerSum
