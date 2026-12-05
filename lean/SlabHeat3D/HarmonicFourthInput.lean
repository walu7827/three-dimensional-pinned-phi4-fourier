import SlabHeat3D.HarmonicQuadraticInput
namespace SlabHeat3D
open Finset MeasureTheory ProbabilityTheory Filter Set
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Interval Real Topology NNReal ENNReal InnerProductSpace ProbabilityTheory Matrix
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg he hs
local notation "ρ" => referenceGibbs U
variable {t : ℝ}

/-- R9 §3 and R14 §1. The fourth Wick input after the first rise
propagates to the three a rows and the b row of (130). -/
theorem harmonic_fourth_input (ht : 0≤t) {H : J → J → ℂ} (sym : ∀ a b,H a b=H b a) :
    harmonicTransition U t (energyAppellTensor U ρ (complexRaise U⁻¹ (halfSlots H)))=
      energyAppellTensor U ρ (-symSlots (∑ i,rowTensor (fourLabelRows U H t i))) := by
  rw [harmonic_wick_transition hν hg he hs ht,first_label_rise _ sym,
    propagate_negative,propagate_sym_slots,propagate_sum]
  simp_rw [propagate_four_rows]

end
end SlabHeat3D
