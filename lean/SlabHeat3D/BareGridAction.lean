import SlabHeat3D.BareGridLine
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate Matrix
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000

open Fin.CommRing Matrix ProbabilityTheory
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "Ph" => Phase n M
local notation "Sq" => Matrix J J ℂ
local notation "TG" => Function.HasTemperateGrowth
local notation "unitRow" => (fun b : J => (Pi.single b 1 : J → ℝ))
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "W" => hartreeEnergyRoot n M hν zero_le_one he hs
local notation "ρ" => referenceGibbs W
local notation "D" => decodeEnergy W⁻¹
local notation "U" => bareRoot ν n M
local notation "aRow" => (fun i : I => energyTestRow U (siteTestRow i))

theorem bare_action_neg {X : ℝ} {A : Sq} {F : PacketPoint → Matrix Bool Bool ℂ}
    (a : BareGridAction X A F) : BareGridAction X (-A) (fun z => -F z) := by
  intro v k i
  rw [neg_mulVec]
  have e (w : J → ℂ) : gridPair (-w) k i= -gridPair w k i := by
    simp [gridPair,gridTransform]
  rw [e,a]
  simp only [Matrix.neg_apply,neg_mul,sum_neg_distrib]

theorem bare_action_branch (f : PacketPoint → ℂ) (X : ℝ) :
    BareGridAction (n:=n) (M:=M) X (bareBranchBoard f X) (branchMatrix f) := by
  intro v k i
  have e (j : Bool) (y : I) :
      gridTransform (fun x => bareBranchBoard f X (energyIndex i x) (energyIndex j y)) k=
        slabChar k y*branchMatrix f (gridPoint X k) i j := by
    have a (x : I) : bareBranchBoard f X (energyIndex i x) (energyIndex j y)=
        bareGridLine X (fun z => branchMatrix f z j i) (-y+x) := by
      rw [bare_branch_symmetric]
      simp only [bareBranchBoard,bareGridLine,(energy_index_read _ _).1,(energy_index_read _ _).2]
    simp_rw [a,bare_line_transform,bare_grid_reverse,branch_matrix_transpose]
  simp only [gridPair,gridTransform,mulVec,dotProduct,mul_sum]
  rw [sum_comm,energy_index_sum]
  apply sum_congr rfl
  intro j _
  simp_rw [←mul_assoc,←sum_mul]
  change (∑ y,gridTransform (fun x => bareBranchBoard f X (energyIndex i x) (energyIndex j y)) k*
    v (energyIndex j y))=_
  simp_rw [e]
  exact sum_congr rfl fun y _ => by ring

/-- The undamped position and energy rows of R9, in the same order of
matrix multiplication as the frozen output in (77). -/
def barePositionMatrix (ν t : ℝ) : Sq :=
  periodicTwoTime ν t*complexChart (bareRoot ν n M)

def barePositionSymbol (ν t : ℝ) (z : PacketPoint) : Matrix Bool Bool ℂ :=
  let C : Matrix Bool Bool ℂ := lineSymbol ν t z
  let R : Matrix Bool Bool ℂ := bareSymbol ν z
  C*R

def bareFlowSymbol (ν t : ℝ) (z : PacketPoint) : Matrix Bool Bool ℂ :=
  let R : Matrix Bool Bool ℂ := bareSymbol ν z
  R*barePositionSymbol ν t z

theorem bare_action_position (hν : 0<ν) (X t : ℝ) :
    BareGridAction (n:=n) (M:=M) X (barePositionMatrix ν t) (barePositionSymbol ν t) := by
  have a : BareGridAction X (periodicTwoTime ν t : Sq) (fun z => lineSymbol ν t z) :=
    fun v k i => periodic_line_action hν t v k i
  have b : BareGridAction X (complexChart U) (fun z => bareSymbol ν z) :=
    fun v k i => bare_chart_multiplier hν v k i
  exact bare_action_mul a b

theorem bare_action_flow (hν : 0<ν) (X t : ℝ) :
    BareGridAction (n:=n) (M:=M) X (complexStiffness (bareRotation ν t)) (bareFlowSymbol ν t) := by
  have b : BareGridAction X (complexChart U) (fun z => bareSymbol ν z) :=
    fun v k i => bare_chart_multiplier hν v k i
  rw [←bare_two_time_rotation hν]
  exact bare_action_mul b (bare_action_position hν X t)

/-- The second row is evaluated at the reversed wave. There is no
complex conjugation or momentum reversal in this pairing. -/
theorem bare_action_link {X : ℝ} {A B : Sq} {F G : PacketPoint → Matrix Bool Bool ℂ}
    (a : BareGridAction X A F) (b : BareGridAction X B G) (i j : Bool) (x y : I) :
    A (energyIndex i x) ⬝ᵥ B (energyIndex j y)=
      bareGridLine X (shiftLink (fun z => F z i) (fun z => G z j)) (-x+y) := by
  have v : (slabVolume n M:ℂ)≠0 := by exact_mod_cast (slab_volume_pos (n:=n) (M:=M)).ne'
  have r (k : SlabGrid n M) (l : Bool) : gridPair (B (energyIndex j y)) k l=
      slabChar k y*G (reverseWave (gridPoint X k)) j l := by
    simp only [gridPair,bare_action_entry b,bare_line_transform,bare_grid_reverse]
  have e := bare_grid_inversion (fun u => (A *ᵥ B (energyIndex j y)) (energyIndex i u)) x
  change (A *ᵥ B (energyIndex j y)) (energyIndex i x)=_
  rw [bareGridLine,eq_div_iff v,mul_comm,←e]
  apply sum_congr rfl
  intro k _
  change slabChar k (-x)*gridPair (A *ᵥ B (energyIndex j y)) k i=_
  rw [a,slab_char_add,shiftLink]
  simp_rw [r,mul_sum]
  exact sum_congr rfl fun l _ => by ring

end
end SlabHeat3D
