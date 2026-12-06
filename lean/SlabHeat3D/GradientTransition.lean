import SlabHeat3D.GradientRestart
namespace SlabHeat3D
open Finset Matrix Filter MeasureTheory Set
open scoped Matrix Real Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "Conf" => Field n M
local notation "Ph" => Phase n M
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
local notation "W" => Set.Icc (0:ℝ)

open ProbabilityTheory
open scoped NNReal ENNReal ContDiff
local notation "Ω" => GradientNoise n M
local notation "P" => gradientNoiseLaw n M
local notation "TG" => Function.HasTemperateGrowth
variable (c : Field n M) (hc : ∀ i,0≤c i) {h : ℝ} (hh : h ∈ W 1)
local notation "ρ" => staticLaw ν g ε c h
local notation "Y" => gradientState ν g ε c h
local notation "Z" => Measure.prod ρ P

/-- Apply the short transition first. The weight stays at the original point. -/
def gradientTransition (ν g ε : ℝ) (c : Conf) (h : ℝ) (f l : Ph → ℝ) (t u : ℝ≥0) :=
  ∫ z,f (gradientState ν g ε c h t (gradientState ν g ε c h u z.1.1 z.1.2) z.2)*l z.1.1
    ∂(((staticLaw ν g ε c h).prod P).prod P)

include hν hg he hc hh
theorem gradient_transition_eq {f l : Ph → ℝ} (hf : TG f) (hl : TG l) (t u : ℝ≥0) :
    gradientTransition ν g ε c h f l t u=
      ∫ z,f (Y (u+t) z.1 z.2)*l z.1 ∂Z := by
  letI := static_probability hν hg he c hc hh
  let A := fun z : Ph × Ω => (z.1,Y u z.1 z.2)
  have ma : Measurable A := measurable_fst.prodMk (measurable_gradient_state hg he c hc hh u)
  have pa : MeasurePreserving A Z ((Z).map A) := ⟨ma,rfl⟩
  let F := fun z : (Ph × Ph) × Ω => f (Y t z.1.2 z.2)*l z.1.1
  have mf : Measurable F := (hf.1.continuous.measurable.comp
    ((measurable_gradient_state hg he c hc hh t).comp
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).mul
        (hl.1.continuous.measurable.comp (measurable_fst.comp measurable_fst))
  have e := gradient_restart_law (ν:=ν) hg he c hc hh ρ u
  refine ((pa.prod (MeasurePreserving.id P)).hasLaw.integral_comp
    mf.aestronglyMeasurable).trans ((e.hasLaw.integral_comp mf.aestronglyMeasurable).symm.trans ?_)
  apply integral_congr_ae
  have d : MeasurePreserving Prod.snd Z P := measurePreserving_snd
  filter_upwards [d.quasiMeasurePreserving.ae (gradient_state_restart (ν:=ν) hg he c hc hh u)] with z hz
  rw [hz z.1 t]
  rfl

end
end SlabHeat3D
