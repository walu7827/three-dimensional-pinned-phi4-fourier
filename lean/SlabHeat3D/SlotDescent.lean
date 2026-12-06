import SlabHeat3D.SlotObservable
import SlabHeat3D.SlotContraction
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open ProbabilityTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory
open scoped Matrix
variable {n M d : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Ph" => Phase n M
local notation "Pol" => ParityPolynomial (Phase n M)

variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
local notation "π₁" => gibbsGradeProjection (n:=n) (M:=M) hν hg he
local notation "Q" => gibbsNextGrade (n:=n) (M:=M) hν hg he
local notation "v" => realTrial hν hg he

local notation "O" => slotObservable hν hg he
local notation "V" => slabVolume n M

def slotGramError (U : Matrix I I ℝ) (a b : SlotArray J (d+2)) :=
  ⟪(O U a).val,(O U b).val⟫_ℝ/V-slotMetric V a b

theorem slot_descent_pair (hn : 0<n) (U A : Matrix I I ℝ) (h : A*U=1)
    (a : SlotArray J (d+2)) (b : SlotArray J (d+4))
    {p : Ph → ℝ} (hp : Pol (d+4) p) (e : v hp.temperate=(O U b).val) :
    ⟪(O U a).val,π₁ d (v (physical_trial_generator_temperate ν g ε 0 hp.temperate))⟫_ℝ=
      -ε*⟪(O U (slotRaise A a)).val,(O U b).val⟫_ℝ := by
  obtain ⟨f,hf,w⟩ := slot_lower_correction hν hg he U a
  have q := (energy_slots_degree U a).sub hf.pad
  have m : v hp.temperate ∈ Q (d+2) := e.symm ▸ (O U b).property
  have r : v q.temperate ∈ Q d := by rw [show v q.temperate=(O U a).val from w]; exact (O U a).property
  have t := adjacent_blocks_skew hν hg he hn hp q m r
  rw [slot_projected_upper hν hg he hn U A h a q w,e,
    show v q.temperate=(O U a).val from w,real_inner_smul_right,real_inner_comm (O U (slotRaise A a)).val] at t
  rw [t,neg_mul]

/-- The signed defect from replacing the true downward block by minus
epsilon times the factorial adjoint uses both neighboring Gibbs metrics. -/
theorem slot_descent_error (hn : 0<n) (U A : Matrix I I ℝ) (h : A*U=1)
    {a : SlotArray J (d+2)} {b : SlotArray J (d+4)} (ha : SlotSymmetric a) (hb : SlotSymmetric b)
    {p : Ph → ℝ} (hp : Pol (d+4) p) (e : v hp.temperate=(O U b).val) :
    ⟪(O U a).val,π₁ d (v (physical_trial_generator_temperate ν g ε 0 hp.temperate))+
      ε • (O U (slotAdjoint A b)).val⟫_ℝ/V=
    ε*(slotGramError hν hg he U a (slotAdjoint A b)-
      slotGramError hν hg he U (slotRaise A a) b) := by
  rw [inner_add_right,real_inner_smul_right,slot_descent_pair hν hg he hn U A h a b hp e,
    slotGramError,slotGramError,slot_metric_adjoint A V ha hb]
  ring

end
end SlabHeat3D
