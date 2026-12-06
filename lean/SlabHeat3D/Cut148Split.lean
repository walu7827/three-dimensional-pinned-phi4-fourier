import SlabHeat3D.Cut148Faces
import SlabHeat3D.Cut148Orbit
import SlabHeat3D.SixthReadChange
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Root" => Matrix S S ℝ

local notation "Ph" => Phase n M
local notation "Six" => Fin 6 → J
local notation "Legs" => Finset (Fin 6)

def connected148 (V : Root) (μ : Measure Ph) (r : ℕ) (u : Six) (b : Legs) :=
  if count148 b=r then jointCumulant μ (fun i x => energyChart V x (u i)) b else 0

def paired148 (V : Root) (μ ρ : Measure Ph) (u : Six) (b : Legs) :=
  if h : b.Nonempty then double148 (pair148 V μ ρ u) b (b.min' h) else 0

/-- The three possible incidences of the true fourth cumulant in
(130), plus all three pairings of the covariance differences. -/
theorem inside148_classes (V : Root) (μ ρ : Measure Ph) (u : Six)
    {b : Legs} (h : b ∈ powersetCard 2 univ) :
    let t := Finset.univ \ b
    inside148 V μ ρ u t=connected148 V μ 1 u t+connected148 V μ 2 u t+
      connected148 V μ 3 u t+paired148 V μ ρ u t := by
  have c : (Finset.univ \ b).card=4 := by
    rw [card_sdiff_of_subset (subset_univ _),(mem_powersetCard.mp h).2]
    decide
  have e := card_pos.mp (show 0<(Finset.univ \ b).card by omega)
  rcases count148_range b h with t|t|t <;> simp [inside148,c,e,connected148,t,paired148]

def piece148 (V : Root) (μ : Measure Ph) (X : ComplexSlots J 6)
    (d : Six → Legs → ℝ) := energyAppellTensor V μ (collect148 X d 2)

theorem pieces148 (V : Root) (μ ρ : Measure Ph) [IsProbabilityMeasure μ]
    (X : ComplexSlots J 6) :
    piece148 V μ X (inside148 V μ ρ)=
      piece148 V μ X (connected148 V μ 1)+piece148 V μ X (connected148 V μ 2)+
      piece148 V μ X (connected148 V μ 3)+piece148 V μ X (paired148 V μ ρ) := by
  funext x
  simp only [piece148,Pi.add_apply,collect148_test]
  have e (u : Six) :
      (∑ b ∈ powersetCard 2 univ,appellCoefficient μ
        (fun i y => energyChart V y (u i)) b x*inside148 V μ ρ u (Finset.univ \ b))=
      ∑ b ∈ powersetCard 2 univ,appellCoefficient μ (fun i y => energyChart V y (u i)) b x*
        (connected148 V μ 1 u (Finset.univ \ b)+connected148 V μ 2 u (Finset.univ \ b)+
        connected148 V μ 3 u (Finset.univ \ b)+paired148 V μ ρ u (Finset.univ \ b)) :=
    sum_congr rfl fun b h => congrArg (_ * ·) (inside148_classes V μ ρ u h)
  simp only [e,mul_add,sum_add_distrib,Complex.ofReal_add,add_mul]

end
end SlabHeat3D.EulerSum
