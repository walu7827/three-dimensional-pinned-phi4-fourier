import SlabHeat3D.SignedSourceStep
namespace SlabHeat3D
open Finset MeasureTheory Set
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Interval Topology NNReal ComplexConjugate
variable {n M k : ℕ} [NeZero M]
local notation "V" => slabVolume n M
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)

local notation "P" => truePair (n:=n) (M:=M) ν g ε
local notation "L" => equilibriumAction ν g ε
variable (hn : 0<n) {T : ℝ} (ξ : ℝ)

variable (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg he hs
local notation "O" => physicalGrade hν hg he U

variable (R : ℕ → ℝ) (w : ℝ → ℂ) (K : ComplexSlots (SlabCoord (Site n M)) 2)
local notation "W" => paperWeights R w ξ
local notation "Y" => layerY U R W K
local notation "X" => nextLayerX U R W K

/-- Index j names the incoming X_{j+1}. In particular j=1 is the
sixth degree input of R20 (178). -/
def incomingRead (T : ℝ) (j : ℕ) :=
  sourceRead ν g ε T ξ (O (X j))

def averageRead (T : ℝ) (j : ℕ) :=
  sourceRead ν g ε T ξ (O (layerMean U (R j) ξ (X j)))

def terminalRead (T : ℝ) (j : ℕ) :=
  portPhase ξ T*P (O (Y (j+1))) T/(V:ℂ)

/-- This error is defined directly from the true generator, independently
of the equality to be proved. -/
def remainderRead (T : ℝ) (j : ℕ) :=
  sourceRead ν g ε T ξ
    (L (O (Y (j+1)))-O (harmonicAction U (Y (j+1)))-(ε:ℂ) • O (X (j+1)))

theorem paper_layer_windows {j : ℕ} (hj : 0<j) (first : 0<R 0)
    (hw : MemLp w 2 (volume.restrict (Icc (0:ℝ) (R 0))))
    (dur : ∀ i ∈ Set.Ico 1 (j+1),1≤R i) (mono : AntitoneOn R (Set.Ico 1 (j+1))) :
    0<R j ∧ layerWindows R W (R j) (j+1) := by
  have last : j ∈ Set.Ico 1 (j+1) := ⟨hj,Nat.lt_succ_self _⟩
  refine ⟨zero_lt_one.trans_le (dur j last),fun i hi => ?_⟩
  by_cases z : i=0
  · subst i
    exact ⟨first,paper_weight_mem ξ hw _,fun h => False.elim (by omega)⟩
  have a : i ∈ Set.Ico 1 (j+1) := ⟨by omega,hi⟩
  have p := zero_lt_one.trans_le (dur i a)
  exact ⟨p,paper_weight_mem ξ hw _,fun h =>
    ⟨mono a last (by omega),paper_weight_unit (R:=R) w ξ h p⟩⟩

theorem later_triangle {j : ℕ} (hj : 0<j) :
    Y (j+1)=layerIntegral U (R j) (trianglePhase (R j) ξ) (X j) := by
  rw [layerY,show W j=trianglePhase (R j) ξ from funext fun t => if_neg hj.ne']
  rfl

end
end SlabHeat3D
