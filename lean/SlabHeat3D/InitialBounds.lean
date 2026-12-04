import SlabHeat3D.InitialCurvature
import SlabHeat3D.WindowGrowth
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
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
local notation "X₀" => initialFlow hν hg he T
local notation "Y₀" => firstInitial hν hg he T
local notation "Z₀" => secondInitial hν hg he T

def phaseFactor (ν : ℝ) := max (√2/ν) (√2)

def driftBase (n M : ℕ) [NeZero M] (ν g : ℝ) :=
  1+‖harmonicSlabDrift (n:=n) (M:=M) ν g‖

include hν hg he in
theorem phase_factor_bound (x : Phase n M) :
    ‖x‖≤phaseFactor ν*√(energy ν g ε x) := by
  have a := phase_norm_of_energy_le hν hg he (x:=x) le_rfl
  rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤2),mul_div_right_comm] at a
  rwa [phaseFactor,max_mul_of_nonneg _ _ (Real.sqrt_nonneg _)]

theorem component_q_le (x : Phase n M) (i : I) : ‖x.1 i‖≤‖x‖ :=
  (norm_le_pi_norm x.1 i).trans (norm_fst_le x)

theorem component_p_le (x : Phase n M) (i : I) : ‖x.2 i‖≤‖x‖ :=
  (norm_le_pi_norm x.2 i).trans (norm_snd_le x)

include he in
theorem curvature_bound (X Y : R) {u : ℝ} (hu : 0≤u) (b : ∀ t : H, ‖X t‖≤u) :
    ‖curvatureLoad ε X Y‖≤6*ε*u*‖Y‖*‖Y‖ := by
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro t
  rw [Prod.norm_def]
  refine max_le (by change ‖(0 : Field n M)‖≤_; rw [norm_zero]; positivity)
    ((pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_)
  change ‖6*ε*(X t).1 i*(Y t).1 i*(Y t).1 i‖≤_
  simp only [norm_mul,Real.norm_of_nonneg he,Real.norm_of_nonneg (show (0:ℝ)≤6 by norm_num)]
  have x := (component_q_le (X t) i).trans (b t)
  have y := (component_q_le (Y t) i).trans (Y.norm_coe_le_norm t)
  gcongr

theorem initial_bounds (w : BathSample M) (v x : Phase n M) {u : ℝ}
    (h : energyCeiling ν g ε T (x,w) u) :
    let K := driftBase n M ν g+6*√ε*u
    let E := Real.exp (K*T)
    ‖Y₀ w v x‖≤‖v‖*E ∧
    ‖Z₀ w v x‖≤(T:ℝ)*(6*ε*(phaseFactor ν*u)*(‖v‖*E)*(‖v‖*E))*E := by
  intro K E
  have hu := h.1
  have hk : 0<K := by unfold K driftBase; positivity
  have hd : 0≤phaseFactor ν := by unfold phaseFactor; positivity
  have a (t : H) : ‖driftAlong ν g ε (X₀ w x) t‖≤K := by
    refine (slabDrift_fderiv_le ν hg he (X₀ w x t)).trans (add_le_add
      (le_add_of_nonneg_left zero_le_one) (mul_le_mul_of_nonneg_left (h.2 t t.property) (by positivity)))
  have y : ‖Y₀ w v x‖≤‖v‖*E :=
    (record_linear_bound _ hk a (first_initial_equation hν hg he w v x)).trans
      (mul_le_mul_of_nonneg_right ((ContinuousMap.norm_le _ (norm_nonneg v)).mpr
        (fun _ => le_rfl)) (Real.exp_pos _).le)
  refine ⟨y,?_⟩
  have z := record_linear_bound _ hk a (second_initial_equation hν hg he w v x)
  rw [norm_neg] at z
  apply z.trans
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  apply (primitive_bound _).trans
  apply mul_le_mul_of_nonneg_left _ T.coe_nonneg
  apply (curvature_bound he (X₀ w x) (Y₀ w v x) (mul_nonneg hd hu)
    (fun t => (phase_factor_bound hν hg he (X₀ w x t)).trans
      (mul_le_mul_of_nonneg_left (h.2 t t.property) hd))).trans
  have hp : 0≤E := (Real.exp_pos _).le
  gcongr


end
end SlabHeat3D
