import SlabHeat3D.PhaseChart
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open ProbabilityTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

def equilibriumInput (w : BathSample M) (t : ℝ) : Phase n M :=
  bathKick 0 (faceRecord w false t) (faceRecord w true t)

omit [NeZero M] in
theorem equilibrium_input_continuous (w : BathSample M) :
    Continuous (equilibriumInput (n:=n) w) :=
  bathKick_continuous 0 (faceRecord_continuous w false) (faceRecord_continuous w true)

def energyInput (V : Matrix I I ℝ) (w : BathSample M) (t : ℝ) :=
  encodePhase V (equilibriumInput w t)

theorem energy_input_continuous (V : Matrix I I ℝ) (w : BathSample M) :
    Continuous (energyInput V w) :=
  (encodePhase V).continuous.comp (equilibrium_input_continuous w)

def referencePath (V : Matrix I I ℝ) (z : PreparedSample n M) (t : ℝ) :=
  decodePhase V⁻¹ (forcedState (slabLinear V) (encodePhase V z.1) (energyInput V z.2) t)

variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg he hs
local notation "H₀" => physicalHartree n M hν hg he hs

theorem reference_record (z : PreparedSample n M) (T : ℝ) :
    IsRecord (referenceDrift H₀) (actualDrive 0 z) z.1 T (referencePath U z) := by
  let D := slabLinear U
  let W := energyInput U z.2
  let Y := forcedState D (encodePhase U z.1) W
  have c : Continuous Y := forced_continuous _ _ _ (energy_input_continuous U z.2)
  have h := forced_record D (encodePhase U z.1) W (energy_input_continuous U z.2) T
  refine ⟨((decodePhase U⁻¹).continuous.comp c).continuousOn,?_⟩
  intro t ht
  have e := congrArg (decodePhase U⁻¹) (h.2 t ht)
  have i : IntervalIntegrable (fun r => D (Y r)) volume 0 t :=
    (D.continuous.comp c).intervalIntegrable _ _
  change decodePhase U⁻¹ (Y t)=decodePhase U⁻¹
    (encodePhase U z.1+(∫ r in (0:ℝ)..t, D (Y r))+(W t-W 0)) at e
  rw [map_add,map_add,map_sub,←(decodePhase U⁻¹).intervalIntegral_comp_comm i] at e
  have a (r : ℝ) : decodePhase U⁻¹ (W r)=actualDrive 0 z r := decode_encode hν hg he hs _
  simp_rw [a,decode_encode hν hg he hs,show D=slabLinear U from rfl,
    decode_drift hν hg he hs] at e
  exact e

theorem reference_unique (z : PreparedSample n M) {T : ℝ} {X : ℝ → Phase n M}
    (h : IsRecord (referenceDrift H₀) (actualDrive 0 z) z.1 T X) :
    EqOn X (referencePath U z) (Icc 0 T) :=
  h.eqOn (reference_smooth _) (actualDrive_continuous 0 z)
    (reference_record hν hg he hs z T)


end
end SlabHeat3D
