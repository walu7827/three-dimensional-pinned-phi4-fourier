import SlabHeat3D.InheritedMass
namespace SlabHeat3D
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false

open scoped Matrix
variable {n M k d l : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)

local notation "Mat" => Matrix (Site n M) (Site n M) ℝ
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg he hs
open Set
variable {R : ℝ}
local notation "μ" => volume.restrict (Icc (0:ℝ) R)
local notation "V" => slabVolume n M

theorem weighted_cont_mem {w f : ℝ → ℂ} (hw : MemLp w 2 μ) (hf : Continuous f) :
    MemLp (fun t => w t*f t) 2 μ := by
  have a : AEStronglyMeasurable (fun t => w t*f t) μ :=
    hw.aestronglyMeasurable.mul hf.aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm a]
  simp only [norm_mul,mul_pow]
  exact IntegrableOn.mul_continuousOn ((memLp_two_iff_integrable_sq_norm
    hw.aestronglyMeasurable).mp hw) (hf.norm.pow 2).continuousOn isCompact_Icc

theorem coefficient_cont (B : Mat) (a b : J) : Continuous (fun t => coefficientEntry B t a b) :=
  continuous_iff_continuousAt.mpr fun t => (coefficient_entry_deriv B t a b).continuousAt

theorem inherited_cont (B : Mat) (h : ℝ) (e : MarkLayout k d) (c : Fin 2 → Bool)
    (K : ComplexSlots J (k+1)) (i j : I) (v : Fin d → J) :
    Continuous (fun t => inheritedTail B t h e c K i j v) := by
  have a := coefficient_cont B
  unfold inheritedTail propagateSlots tensorEntry timedRead readWeight readingRowAt
  fun_prop

/-- Y in R20 (177), with the phase included in the time weight. -/
def layerIntegral (B : Mat) (R : ℝ) (w : ℝ → ℂ) (K : ComplexSlots J k) : ComplexSlots J k :=
  ∫ t in Icc (0:ℝ) R,w t • propagateSlots B t K

theorem layer_read (B : Mat) {w : ℝ → ℂ} (hw : MemLp w 2 μ)
    (K : ComplexSlots J k) (h : ℝ) (e : MarkLayout k d) (c : Fin 2 → Bool)
    (z : (Fin d → J) × I) :
    timedRead B h e c (layerIntegral B R w K) z=
      ∫ t,w t*timedRead B h e c (propagateSlots B t K) z ∂μ := by
  have p (v : Fin k → J) : Continuous (fun t => propagateSlots B t K v) := by
    have a := coefficient_cont B
    unfold propagateSlots tensorEntry
    fun_prop
  have g (v : Fin k → J) : Integrable (fun t => w t*propagateSlots B t K v) μ :=
    (weighted_cont_mem hw (p v)).integrable (by norm_num)
  have a (v : Fin k → J) : layerIntegral B R w K v=∫ t,w t*propagateSlots B t K v ∂μ :=
    eval_integral (f:=fun t => w t • propagateSlots B t K) g v
  unfold timedRead
  simp_rw [a,←integral_const_mul]
  rw [←integral_finset_sum _ (fun b _ => (g (putMarks e b z.1)).const_mul
    (readWeight B h c z.2 b:ℂ))]
  apply integral_congr_ae; filter_upwards with t
  rw [mul_sum]; exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
end
end SlabHeat3D
