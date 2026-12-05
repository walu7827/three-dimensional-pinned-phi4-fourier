import SlabHeat3D.PhysicalResponseReturn
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Constructions.Polish.Basic
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal Matrix SchwartzMap InnerProductSpace ComplexConjugate Interval ContDiff
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000

variable {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
variable {ρ : Measure α} {σ : Measure β} [IsFiniteMeasure ρ] [IsFiniteMeasure σ]
local notation "K" => Lp ℂ 2 σ
local instance : Fact ((2:ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩

/-- Sections are used twice in (113), first at fixed X, then at fixed a. -/
def raySection (σ : Measure β) (f : α × β → ℂ) (a : α) : Lp ℂ 2 σ := by
  classical
  exact if h : MemLp (fun b => f (a,b)) 2 σ then h.toLp _ else 0

theorem ray_section_ae {f : α × β → ℂ} (m : MemLp f 2 (ρ.prod σ)) :
    ∀ᵐ a ∂ρ,⇑(raySection σ f a) =ᵐ[σ] fun b => f (a,b) := by
  have i := (memLp_two_iff_integrable_sq_norm m.aestronglyMeasurable).mp m
  filter_upwards [m.aestronglyMeasurable.prodMk_left,i.prod_right_ae] with a c j
  have h := (memLp_two_iff_integrable_sq_norm c).mpr j
  rw [raySection,dif_pos h]
  exact h.coeFn_toLp

omit [IsFiniteMeasure σ] in
theorem ray_section_square (g : K) {f : β → ℂ} (e : ⇑g =ᵐ[σ] f) :
    ‖g‖^2=∫ b,‖f b‖^2 ∂σ := by
  rw [←real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [e] with b h
  rw [real_inner_self_eq_norm_sq,h]

variable [MeasurableSpace.CountablyGenerated β]

omit [IsFiniteMeasure ρ] in
private theorem section_meas {F : α → K}
    (d : ∀ y : K,AEMeasurable (fun a => dist (F a) y ^ 2) ρ) :
    AEStronglyMeasurable F ρ := by
  letI := borel K
  letI : BorelSpace K := ⟨rfl⟩
  obtain ⟨u,hu⟩ := TopologicalSpace.exists_dense_seq (K)
  let D := fun x : K => fun i => dist x (u i)^2
  have c : Continuous D := continuous_pi fun i => (continuous_id.dist continuous_const).pow 2
  have j : Function.Injective D := by
    intro x y h
    have e : (fun z => dist x z^2)=(fun z => dist y z^2) :=
      hu.equalizer ((continuous_const.dist continuous_id).pow 2)
        ((continuous_const.dist continuous_id).pow 2) h
    have t := congrFun e y
    simpa using t
  exact ((c.measurableEmbedding j).aemeasurable_comp_iff.mp
    (aemeasurable_pi_lambda (D ∘ F) (fun i => d (u i)))).aestronglyMeasurable

theorem ray_section_mem {f : α × β → ℂ} (m : MemLp f 2 (ρ.prod σ)) :
    MemLp (raySection σ f) 2 ρ := by
  have e := ray_section_ae m
  have c : AEStronglyMeasurable (raySection σ f) ρ := by
    apply section_meas
    intro y
    have v := (Lp.aestronglyMeasurable y).comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_snd (μ:=ρ))
    refine (((m.aestronglyMeasurable.sub v).norm.pow 2).integral_prod_right').aemeasurable.congr ?_
    filter_upwards [e] with a h
    rw [dist_eq_norm]
    exact (ray_section_square _ ((Lp.coeFn_sub _ y).trans (h.sub (Filter.EventuallyEq.refl _ _)))).symm
  apply (memLp_two_iff_integrable_sq_norm c).mpr
  have i := (memLp_two_iff_integrable_sq_norm m.aestronglyMeasurable).mp m
  apply i.integral_prod_left.congr
  filter_upwards [e] with a h
  exact (ray_section_square _ h).symm

end
end SlabHeat3D
