import SlabHeat3D.MomentumRead
import SlabHeat3D.InitialBounds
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

structure WindowControl (ν g ε : ℝ) (T : ℝ≥0) (f : Ω → ℝ) : Prop where
  growth : WindowGrowth ν g ε T f
  meas : Measurable f

variable {f k : PreparedSample n M → ℝ}
local notation "W" => WindowControl (n:=n) (M:=M) ν g ε T

theorem WindowControl.const (a : ℝ) : W (fun _ => a) := ⟨WindowGrowth.const _,measurable_const⟩
theorem WindowControl.mul (a : W f) (b : W k) : W (fun z => f z*k z) :=
  ⟨a.growth.mul b.growth,a.meas.mul b.meas⟩
theorem WindowControl.add (a : W f) (b : W k) : W (fun z => f z+k z) :=
  ⟨a.growth.add b.growth,a.meas.add b.meas⟩
theorem WindowControl.sub (a : W f) (b : W k) : W (fun z => f z-k z) :=
  ⟨a.growth.sub b.growth,a.meas.sub b.meas⟩
theorem WindowControl.sq (a : W f) : W (fun z => f z^2) := by
  simp_rw [pow_two]
  exact a.mul a

variable (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
include hν hg he

theorem WindowControl.integrable (a : W f) : Integrable f (preparedLaw n M ν g ε) :=
  a.growth.integrable hν hg he a.meas

theorem terminal_control (t : H) (d : I) : W (terminalP ν g ε t d) := by
  have hd : 0≤phaseFactor ν := by unfold phaseFactor; positivity
  refine ⟨⟨phaseFactor ν,1,hd,zero_le_one,fun z u h => ?_⟩,
    (siteP d).continuous.measurable.comp (microPath_measurable_at hν hg he 0 t)⟩
  rw [one_mul,←Real.norm_eq_abs]
  exact (component_p_le (microPath ν g ε 0 z t) d).trans
    ((phase_factor_bound hν hg he _).trans (mul_le_mul_of_nonneg_left
      ((h.2 t t.property).trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp u))) hd))

theorem initial_momentum_control (b : I) : W (fun z => z.1.2 b) := by
  have a := terminal_control (n:=n) hν hg he (thermalZero T) b
  have e : terminalP ν g ε (thermalZero T) b=(fun z : Ω => z.1.2 b) := by
    funext z
    simp [terminalP,microPath,preparedState_zero hν hg he]
  rwa [e] at a

theorem first_momentum_control (t : H) (d b : I) : W (momentumJ ν g ε t d b) := by
  let v := momentumDirection b
  let B := driftBase n M ν g
  refine ⟨⟨‖v‖*Real.exp (B*T),6*√ε*T,by positivity,by positivity,fun z u h => ?_⟩,
    sampleD_measurable (terminal_control hν hg he t d).meas
      (fun w => momentum_read_smooth hν hg he t w d) b⟩
  rw [(momentum_read_derivatives hν hg he t z d b).1,←Real.norm_eq_abs]
  apply (component_p_le _ _).trans
  apply (ContinuousMap.norm_coe_le_norm _ t).trans
  apply (initial_bounds hν hg he z.2 v z.1 h).1.trans
  rw [mul_assoc ‖v‖,←Real.exp_add]
  exact le_of_eq (by unfold B; congr 2; ring)

theorem second_momentum_control (t : H) (d b : I) : W (momentumZ ν g ε t d b) := by
  let v := momentumDirection b
  let B := driftBase n M ν g
  have hd : 0≤phaseFactor ν := by unfold phaseFactor; positivity
  refine ⟨⟨(T:ℝ)*6*ε*phaseFactor ν*‖v‖^2*Real.exp (3*B*T),1+18*√ε*T,
    by positivity,by positivity,fun z u h => ?_⟩,
    sampleD_measurable (first_momentum_control hν hg he t d b).meas
      (fun w => momentum_smoothD (momentum_read_smooth hν hg he t w d) b) b⟩
  rw [(momentum_read_derivatives hν hg he t z d b).2,←Real.norm_eq_abs]
  apply (component_p_le _ _).trans
  apply (ContinuousMap.norm_coe_le_norm _ t).trans
  apply (initial_bounds hν hg he z.2 v z.1 h).2.trans
  let L := (B+6*√ε*u)*T
  have hu := h.1
  have e : u≤Real.exp u := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp u)
  calc
    _ ≤ (T:ℝ)*(6*ε*(phaseFactor ν*Real.exp u)*(‖v‖*Real.exp L)*(‖v‖*Real.exp L))*Real.exp L := by
      dsimp only [L,B]
      gcongr
    _ = (T:ℝ)*6*ε*phaseFactor ν*‖v‖^2*Real.exp (u+L+L+L) := by
      simp only [Real.exp_add]
      ring
    _ = _ := by
      rw [mul_assoc _ (Real.exp (3*B*T)),←Real.exp_add]
      congr 2
      unfold L
      ring


end
end SlabHeat3D
