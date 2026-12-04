import SlabHeat3D.GradientRestart
import SlabHeat3D.BathTailMoment
namespace SlabHeat3D
open Finset Matrix Filter MeasureTheory Set
open scoped Matrix Real Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]

open ProbabilityTheory
open scoped NNReal ENNReal ContDiff

/-- A nonnegative majorant with every integer moment on a fixed
window. No uniformity in the slab or the window is required here. -/
structure MomentBound {Z : Type*} [MeasurableSpace Z] (μ : Measure Z) (A : Z → ℝ) : Prop where
  meas : Measurable A
  pos : ∀ z,0≤A z
  moment : ∀ k : ℕ,Integrable (fun z => A z^k) μ

variable {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} {A B : Z → ℝ}

theorem moment_integrable (a : MomentBound μ A) : Integrable A μ := by
  simpa using a.moment 1

theorem moment_constant [IsFiniteMeasure μ] {r : ℝ} (hr : 0≤r) :
    MomentBound μ (fun _ => r) :=
  ⟨measurable_const,fun _ => hr,fun _ => integrable_const _⟩

theorem moment_add (a : MomentBound μ A) (d : MomentBound μ B) :
    MomentBound μ (fun z => A z+B z) := by
  refine ⟨a.meas.add d.meas,fun z => add_nonneg (a.pos z) (d.pos z),fun k => ?_⟩
  apply (((a.moment k).add (d.moment k)).const_mul (2^k : ℝ)).mono'
    ((a.meas.add d.meas).pow_const k).aestronglyMeasurable
  apply ae_of_all
  intro z
  have p := a.pos z
  have q := d.pos z
  rw [Real.norm_of_nonneg (by positivity)]
  change _≤2^k*(A z^k+B z^k)
  rcases le_total (A z) (B z) with e|e
  · apply (pow_le_pow_left₀ (by positivity) (show A z+B z≤2*B z by linarith only [e]) k).trans
    rw [mul_pow]
    gcongr
    exact le_add_of_nonneg_left (by positivity)
  · apply (pow_le_pow_left₀ (by positivity) (show A z+B z≤2*A z by linarith only [e]) k).trans
    rw [mul_pow]
    gcongr
    exact le_add_of_nonneg_right (by positivity)

theorem moment_pow (a : MomentBound μ A) (k : ℕ) : MomentBound μ (fun z => A z^k) :=
  ⟨a.meas.pow_const _,fun z => pow_nonneg (a.pos z) _,fun j => by
    simpa only [pow_mul] using a.moment (k*j)⟩

theorem moment_mul (a : MomentBound μ A) (d : MomentBound μ B) :
    MomentBound μ (fun z => A z*B z) := by
  refine ⟨a.meas.mul d.meas,fun z => mul_nonneg (a.pos z) (d.pos z),fun k => ?_⟩
  have m {F : Z → ℝ} (e : MomentBound μ F) : MemLp (fun z => F z^k) 2 μ :=
    (memLp_two_iff_integrable_sq (e.meas.pow_const k).aestronglyMeasurable).mpr
      ((moment_pow e k).moment 2)
  simp only [mul_pow]
  exact (m a).integrable_mul (m d)

theorem moment_pull {Y : Type*} [MeasurableSpace Y] {σ : Measure Y} {u : Y → Z}
    (a : MomentBound μ A) (hu : MeasurePreserving u σ μ) :
    MomentBound σ (fun z => A (u z)) :=
  ⟨a.meas.comp hu.measurable,fun _ => a.pos _,fun k => hu.integrable_comp_of_integrable (a.moment k)⟩

theorem moment_sum [IsFiniteMeasure μ] {ι : Type*} (s : Finset ι)
    (f : ι → Z → ℝ) (a : ∀ i,MomentBound μ (f i)) :
    MomentBound μ (fun z => ∑ i ∈ s,f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (moment_constant (μ:=μ) (le_refl (0:ℝ)))
  | @insert i s hi ih => simpa only [Finset.sum_insert hi] using moment_add (a i) ih

theorem moment_smaller (a : MomentBound μ A) (m : Measurable B)
    (p : ∀ z,0≤B z) (e : ∀ z,B z≤A z) : MomentBound μ B := by
  refine ⟨m,p,fun k => (a.moment k).mono' (m.pow_const k).aestronglyMeasurable ?_⟩
  exact ae_of_all _ fun z => (Real.norm_of_nonneg (pow_nonneg (p z) k)).le.trans
    (pow_le_pow_left₀ (p z) (e z) k)

end
end SlabHeat3D
