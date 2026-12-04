import SlabHeat3D.ReferenceGraph
import SlabHeat3D.LinearDuhamel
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

def cubicForce (ε : ℝ) (c : Field n M) (x : Phase n M) (i : I) :=
  -ε*((x.1 i)^3-3*c i*x.1 i)

omit [NeZero M] in
theorem cubic_force_continuous (ε : ℝ) (c : Field n M) : Continuous (cubicForce ε c) := by
  unfold cubicForce
  fun_prop

omit [NeZero M] in
theorem kick_vector_continuous : Continuous (kickVector (n:=n) (M:=M)) := by
  apply continuous_pi
  intro j
  cases j
  · exact continuous_const
  · exact continuous_apply _

variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg he hs
local notation "H₀" => physicalHartree n M hν hg he hs

local notation "C₀" => hartreeProfile n M hν hg he hs

include hν hg he in
theorem actual_path_continuous (z : PreparedSample n M) :
    Continuous (microPath ν g ε 0 z) :=
  (preparedState_continuous hν hg he 0 z).comp continuous_real_toNNReal

theorem cubic_split (x : Phase n M) :
    encodePhase U (slabDrift ν g ε x)=slabLinear U (encodePhase U x)+kickVector (cubicForce ε C₀ x) := by
  rw [encode_chart,encode_chart,physical_hartree_drift_split hν hg he hs]
  change _=energyDriftMatrix U *ᵥ energyChart U x+_
  rw [energy_drift_matrix_action]
  funext j
  cases j <;> simp [kickVector,cubicForce,sub_eq_add_neg]

theorem actual_energy_integral (z : PreparedSample n M) {t : ℝ} (ht : 0≤t) :
    let Y := fun r => encodePhase U (microPath ν g ε 0 z r)
    Y t=encodePhase U z.1+(∫ r in (0:ℝ)..t,
      slabLinear U (Y r)+kickVector (cubicForce ε C₀ (microPath ν g ε 0 z r)))+
      (energyInput U z.2 t-energyInput U z.2 0) := by
  intro Y
  have k := (preparedState_record hν hg he 0 t.toNNReal z).2 t ⟨ht,Real.le_coe_toNNReal _⟩
  change microPath ν g ε 0 z t=z.1+(∫ r in (0:ℝ)..t, slabDrift ν g ε (microPath ν g ε 0 z r))+
    (actualDrive 0 z t-actualDrive 0 z 0) at k
  have c : Continuous (fun r => slabDrift ν g ε (microPath ν g ε 0 z r)) :=
    (smooth_slabDrift _ _ _).continuous.comp (actual_path_continuous hν hg he z)
  have e := congrArg (encodePhase U) k
  rw [map_add,map_add,map_sub,←(encodePhase U).intervalIntegral_comp_comm (c.intervalIntegrable 0 t)] at e
  simp_rw [cubic_split hν hg he hs] at e
  exact e

/-- Same initial point, same bath sample. The compensating force
is evaluated on the full nonlinear path for the entire time interval. -/
theorem actual_duhamel (z : PreparedSample n M) {t : ℝ} (ht : 0≤t) :
    microPath ν g ε 0 z t=referencePath U z t+
      decodePhase U⁻¹ (linearConvolution (slabLinear U)
        (fun r => kickVector (cubicForce ε C₀ (microPath ν g ε 0 z r))) t) := by
  have c := actual_path_continuous hν hg he z
  have f := kick_vector_continuous.comp ((cubic_force_continuous ε C₀).comp c)
  have h := linear_duhamel (slabLinear U) _ f (encodePhase U z.1)
    (energy_input_continuous U z.2) ((encodePhase U).continuous.comp c) (T:=t)
    (fun _ a => actual_energy_integral hν hg he hs z a.1)
  have k := congrArg (decodePhase U⁻¹) (h (show t∈Icc 0 t from ⟨ht,le_rfl⟩))
  change decodePhase U⁻¹ (encodePhase U (microPath ν g ε 0 z t))=decodePhase U⁻¹ (_+_) at k
  rw [decode_encode hν hg he hs,map_add] at k
  exact k


end
end SlabHeat3D
