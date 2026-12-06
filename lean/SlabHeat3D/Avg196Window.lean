import SlabHeat3D.Slice194Result
import SlabHeat3D.PolarEndpoint
import SlabHeat3D.GradeSourceBounds
import SlabHeat3D.SignedSourceStep
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192

variable {n M k : ℕ} [NeZero M] {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4) {R : ℝ} (ξ : ℝ)
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "X" => ComplexSlots J (k+1)
local notation "S" => symmetricTensors J (k+1)

private theorem mem196 {w : ℝ → ℂ} (c : Continuous w) :
    MemLp w 2 (volume.restrict (Icc (0:ℝ) R)) := by
  rw [memLp_two_iff_integrable_sq_norm c.aestronglyMeasurable]
  exact (c.norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc

private theorem sym196 (x : S) {w : ℝ → ℂ} (hw : MemLp w 2 (volume.restrict (Icc (0:ℝ) R))) :
    layerIntegral U R w x.val ∈ S := by
  intro σ v
  have h : x.val ∘ slotPerm σ=x.val := funext (x.property σ)
  exact congrFun ((layer_permute U hw x.val σ).symm.trans
    (congrArg (layerIntegral U R w (k:=k+1)) h)) v

theorem mean_sym196 (x : S) : layerMean U R ξ x.val ∈ S :=
  Submodule.smul_mem _ _ (sym196 p a s x (mem196 (by unfold portPhase; fun_prop)))

theorem window196 (hr : 0<R) (x : S) :
    layerIntegral U R (trianglePhase R ξ) x.val ∈ S ∧
    layerSize (layerIntegral U R (trianglePhase R ξ) x.val)≤R*layerSize x.val := by
  have hw := mem196 (R:=R) (w:=trianglePhase R ξ) (by unfold trianglePhase portPhase; fun_prop)
  refine ⟨sym196 p a s x hw,?_⟩
  let f := fun t => trianglePhase R ξ t • propagateSlots U t x.val
  have h := length_integral_le (μ:=volume.restrict (Icc (0:ℝ) R)) (f:=f)
    (fun v => (weighted_cont_mem hw (propagate_continuous U x.val v)).integrable (by norm_num))
    (integrable_const (cLength x.val)) (by
      filter_upwards [triangle_phase_unit hr ξ,ae_restrict_mem measurableSet_Icc] with t b ht
      unfold f
      rw [coeff_smul]
      exact (mul_le_of_le_one_left (Real.sqrt_nonneg _) b).trans
        (Real.sqrt_le_sqrt (propagate_contract p zero_le_one a s ht.1 x.val)))
  rw [setIntegral_const,Real.volume_real_Icc,sub_zero,max_eq_left hr.le,smul_eq_mul] at h
  unfold layerSize
  rw [←mul_div_assoc,show layerIntegral U R (trianglePhase R ξ) x.val=
    fun v => ∫ t in Icc 0 R,f t v from funext (layer_apply U hw x.val)]
  exact div_le_div_of_nonneg_right h (Real.sqrt_nonneg _)

theorem pair196 (K : X) : pairAtZero U⁻¹ K≤readingScale ν^2*layerSize K := by
  apply pair_at_zero_le _ _ (mul_nonneg (sq_nonneg _) (layer_size_nonneg _))
  intro e b c
  let u := Equiv.refl (Site n M)
  have h := test_bound194 (pairLayout e) (row_norm192 p a s (le_refl 0) b)
    (row_norm192 p a s (le_refl 0) c) u u K
  rw [physical194] at h
  have t (r : Fin 2) (i : I) : ![u,u] r i=i := by fin_cases r <;> rfl
  rw [←timed_read_zero,layerSize,←mul_div_assoc,sq]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  simpa only [read193,timedRead,readWeight193,readWeight,t] using h

end
end SlabHeat3D.EulerSum
