import SlabHeat3D.Macro190Source
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "J" => SlabCoord (Site n M)
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
open Matrix

variable {k : ℕ}

private def step200 (V : Matrix S S ℝ) {T : ℝ} {w : ℝ → ℂ}
    (h : MemLp w 2 (volume.restrict (Icc 0 T))) :
    ComplexSlots J k →ₗ[ℂ] ComplexSlots J k where
  toFun := layerIntegral V T w
  map_add' x y := by
    simpa only [Fintype.sum_bool,ite_true,Bool.false_eq_true,ite_false] using
      layer_sum V h (fun b : Bool => if b then x else y)
  map_smul' c x := layer_smul V h c x

/-- The same frequency weight acts on every occurrence of the initial
matrix, through every raise and integral. The index j is the paper layer. -/
theorem layer200_linear (V : Matrix S S ℝ) (R : ℕ → ℝ) (ξ : ℝ) (j : ℕ) :
    ∃ f : ComplexSlots J 2 →ₗ[ℂ] ComplexSlots J (layerPred j+1),
      ∀ x,f x=layerY V R (paperWeights R (fun _ => 1) ξ) x j := by
  induction j with
  | zero => exact ⟨LinearMap.id,fun x => rfl⟩
  | succ j ih =>
    obtain ⟨f,h⟩ := ih
    have w := paper_weight_mem (R:=R) ξ (memLp_const (1:ℂ)) j
    refine ⟨(step200 V w).comp ((complexRaiseMap V⁻¹).comp f),fun x => ?_⟩
    change layerIntegral V (R j) _ (complexRaise V⁻¹ (f x))=_
    rw [h,layerY]

/-- Linearity of the full true pairing on orthogonal coefficients,
including all lower terms of the physical grade. -/
def grade200 (hn : 0<n) {T : ℝ} (ht : 0≤T) (ξ : ℝ) :
    ComplexSlots J (k+1) →ₗ[ℂ] ℂ where
  toFun x := sourceRead ν 1 ε T ξ (physicalGradeMap p zero_le_one a U x)
  map_add' x y := by
    let f := physicalGradeMap (k:=k) p zero_le_one a U
    have mem (z) : MemLp (f z) 2 (gibbs n M ν 1 ε) :=
      temperate_complex_mem p zero_le_one a (grade_growth (physical_grade_spec p zero_le_one a U z))
    have h := source_read_sub p zero_le_one a hn ξ ht (mem (x+y)) (mem y)
    rw [map_add,add_sub_cancel_right] at h
    rw [map_add]
    exact sub_eq_iff_eq_add.mp h.symm
  map_smul' c x := by
    rw [map_smul]
    exact source_read_smul _ _ _ _

end
end SlabHeat3D.EulerSum
