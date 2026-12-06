import SlabHeat3D.SixthBlocks
import SlabHeat3D.SixthCut
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)

variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "G" => gibbs n M ν 1 ε
local notation "H" => referenceGibbs U

local notation "Ph" => Phase n M

local notation "Six" => Fin 6 → J
local notation "Y" => fun (u : Six) i x => energyChart U x (u i)

theorem moment148_mirror (μ : Measure Ph) (h : MeasurePreserving slabReflection μ μ) (u : Six) :
    labelMoment μ (Y (flip148 u))=labelMoment μ (Y u) := by
  funext b
  have t := h.hasLaw.integral_comp
    (linear_label_growth (fun i => energyLeg U (u i)) b).1.continuous.aestronglyMeasurable
  change (∫ y,∏ i ∈ b,energyChart U (slabReflection y) (u i) ∂μ)=labelMoment μ (Y u) b at t
  simp_rw [energy_chart_mirror p zero_le_one a s] at t
  exact t

/-- Even the completely internal contraction cancels only after
summing the mirror-odd coefficients on the same finite slab. -/
theorem constant148_zero (K : ComplexSlots J 6) (odd : ∀ b,K (flip148 b)= -K b) :
    (∑ u : Six,(ratioBlock148 U G H u univ:ℂ)*K u)=0 := by
  have e (u : Six) : ratioBlock148 U G H (flip148 u)=ratioBlock148 U G H u := by
    exact congrArg₂ momentRatio148
      (moment148_mirror p a s G (true_slab_reflection ν ε) u)
      (moment148_mirror p a s H (mirror_reference p a s) u)
  have q := (flip148 (n:=n) (M:=M)).sum_comp
    (fun u => (ratioBlock148 U G H u univ:ℂ)*K u)
  simp only [e,odd,mul_neg,sum_neg_distrib] at q
  linear_combination (norm := ring) -q / 2

end
end SlabHeat3D.EulerSum
