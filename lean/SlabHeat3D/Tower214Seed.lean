import SlabHeat3D.SlotIdentity
import SlabHeat3D.Tower214Symmetry
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology Interval ContDiff
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

variable {n M l : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "Mat" => Matrix I I ℝ
local notation "E" => SlotLevel n M l
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "W" => hartreeEnergyRoot n M p zero_le_one a s

/-- Only transport along equality of the two degree indices. -/
def regrade214 {d e : ℕ} (h : d=e) (x : ComplexSlots J (d+2)) : ComplexSlots J (e+2) :=
  h ▸ x

def start214 (x : ComplexSlots J (layerPred l+3)) : E 0 :=
  regrade214 (layer_degree l) x

theorem read_start214 (x : ComplexSlots J (layerPred l+3)) (z : ℂ) :
    complexObservable p zero_le_one a W (z • start214 (l:=l) x)=
      complexObservable p zero_le_one a W (z • x) := by
  have eq {d e : ℕ} (h : d=e) (y : ComplexSlots J (d+2)) :
      complexObservable p zero_le_one a W (z • regrade214 h y)=
        complexObservable p zero_le_one a W (z • y) := by subst e; rfl
  exact eq (layer_degree l) x

private theorem phase_sym214 (U : Mat) (B ξ : ℝ) (x : ComplexSlots J 2) (j : ℕ) :
    phaseV211 U B ξ x j ∈ symmetricTensors J (layerPred j+3) := by
  let R := growingWindows B n
  let y := nextLayerX U R (paperWeights R (fun _ => 1) ξ) x j
  have h : MemLp (portPhase ξ) 2 (volume.restrict (Icc (0:ℝ) (R j))) := by
    have c : Continuous (portPhase ξ) := by unfold portPhase; fun_prop
    rw [memLp_two_iff_integrable_sq_norm c.aestronglyMeasurable]
    exact (c.norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc
  unfold phaseV211
  apply Submodule.smul_mem
  intro σ v
  have e : y ∘ slotPerm σ=y := by
    funext u
    simp only [Function.comp_apply,y,nextLayerX,complexRaise,slot_raise_symmetric U⁻¹ _ σ u]
  exact congrFun ((layer_permute U h y σ).symm.trans (congrArg (layerIntegral U (R j) (portPhase ξ)) e)) v

/-- Both final weights in (211), with or without the independent input polynomial. -/
theorem seed_sym214 (U : Mat) (B ξ : ℝ) (x : ComplexSlots J 2)
    (P₀ Q₀ : RealPoly211) {y z : ComplexSlots J (layerPred l+3)}
    (hy : y=(slabV195 U B ξ x l).val ∨ y=phaseV211 U B ξ x l)
    (hz : z=y ∨ z=slots203 y (board211 P₀ Q₀ (energyDriftMatrix U)ᵀ)) :
    start214 (l:=l) z ∈ symmetricTensors J (2*l+4) := by
  have h : y ∈ symmetricTensors J (layerPred l+3) := by
    rcases hy with rfl|rfl
    · exact (slabV195 U B ξ x l).property
    · exact phase_sym214 U B ξ x l
  have q : z ∈ symmetricTensors J (layerPred l+3) := by
    rcases hz with rfl|rfl
    · exact h
    · exact grade_sym214 _ h
  have eq {d e : ℕ} (v : d=e) {u : ComplexSlots J (d+2)}
      (w : u ∈ symmetricTensors J (d+2)) :
      regrade214 v u ∈ symmetricTensors J (e+2) := by subst e; exact w
  exact eq (layer_degree l) q

end
end SlabHeat3D.EulerSum
