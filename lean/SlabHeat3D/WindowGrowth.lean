import SlabHeat3D.ThermalEnergyTail
import SlabHeat3D.InitialFlow
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open ProbabilityTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory
open scoped ContDiff
variable {T : ℝ≥0}
local notation "H" => Icc (0:ℝ) (T:ℝ)
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "R" => ThermalRecord n M T
local notation "Ω" => PreparedSample n M
variable {ν g ε : ℝ}

def energyCeiling (ν g ε : ℝ) (T : ℝ≥0) (z : Ω) (u : ℝ) :=
  0≤u ∧ ∀ t ∈ Icc (0:ℝ) (T:ℝ), √(energy ν g ε (microPath ν g ε 0 z t))≤u

/-- Constants may depend on the finite slab and horizon. The ceiling can be
chosen after the exponential rate is known. -/
def WindowGrowth (ν g ε : ℝ) (T : ℝ≥0) (f : Ω → ℝ) : Prop :=
  ∃ C a : ℝ, 0≤C ∧ 0≤a ∧ ∀ z u, energyCeiling ν g ε T z u → |f z|≤C*Real.exp (a*u)

variable {f k : PreparedSample n M → ℝ}

theorem WindowGrowth.const (b : ℝ) : WindowGrowth (n:=n) (M:=M) ν g ε T (fun _ => b) :=
  ⟨|b|,0,abs_nonneg _,le_rfl,fun _ _ _ => by simp⟩

theorem WindowGrowth.mul (hf : WindowGrowth ν g ε T f) (hk : WindowGrowth ν g ε T k) :
    WindowGrowth ν g ε T (fun z => f z*k z) := by
  obtain ⟨C,a,hc,ha,p⟩ := hf
  obtain ⟨D,b,hd,hb,q⟩ := hk
  refine ⟨C*D,a+b,by positivity,by positivity,fun z u h => ?_⟩
  rw [abs_mul,add_mul,Real.exp_add,mul_mul_mul_comm]
  exact mul_le_mul (p z u h) (q z u h) (abs_nonneg _) (by positivity)

theorem WindowGrowth.sum_bound (hf : WindowGrowth ν g ε T f) (hk : WindowGrowth ν g ε T k)
    {r : Ω → ℝ} (b : ∀ z, |r z|≤|f z|+|k z|) : WindowGrowth ν g ε T r := by
  obtain ⟨C,a,hc,ha,p⟩ := hf
  obtain ⟨D,d,hd,hd',q⟩ := hk
  refine ⟨C+D,max a d,by positivity,le_max_of_le_left ha,fun z u h => ?_⟩
  rw [add_mul]
  exact (b z).trans (add_le_add ((p z u h).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left ..) h.1)) hc))
    ((q z u h).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right ..) h.1)) hd)))

theorem WindowGrowth.add (hf : WindowGrowth ν g ε T f) (hk : WindowGrowth ν g ε T k) :
    WindowGrowth ν g ε T (fun z => f z+k z) := hf.sum_bound hk (fun _ => abs_add_le ..)

theorem WindowGrowth.sub (hf : WindowGrowth ν g ε T f) (hk : WindowGrowth ν g ε T k) :
    WindowGrowth ν g ε T (fun z => f z-k z) := hf.sum_bound hk (fun _ => abs_sub ..)

theorem WindowGrowth.integrable (hf : WindowGrowth ν g ε T f)
    (hν : 0<ν) (hg : 0≤g) (he : 0≤ε) (m : Measurable f) :
    Integrable f (preparedLaw n M ν g ε) := by
  obtain ⟨C,a,hc,ha,b⟩ := hf
  obtain ⟨U,_,hu,i,e⟩ := physical_sqrt_energy_exponential (n:=n) (M:=M) hν hg he T
    (show 0<a+1 by linarith)
  apply (i.const_mul C).mono' m.aestronglyMeasurable
  filter_upwards with z
  rw [Real.norm_eq_abs]
  exact (b z (U z) ⟨hu z,e z 0 (by norm_num)⟩).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith : a≤a+1) (hu z))) hc)


end
end SlabHeat3D
