import SlabHeat3D.Return44BoundedInterval
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter
open scoped Matrix ComplexConjugate Topology Interval
open PacketTopology ProbabilityTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 8192

variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Root" => Matrix S S ℝ
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one he hs
local notation "H" => referenceGibbs U

local notation "Rows" => S → J → ℂ

/-- The physical two-point difference in (125), before division by ε².
The first argument of the cross contraction will be a position slot. -/
def delta44 (W : Root) (ν ε : ℝ) (a b : J) : ℂ :=
  ((∫ x,energyLeg 1 a x*energyLeg 1 b x ∂gibbs n M ν 1 ε)-
    ∫ x,energyLeg 1 a x*energyLeg 1 b x ∂referenceGibbs W : ℝ)

def gapCost44 (ν : ℝ) := 2*(forceGapCost ν*(1+1/ν)^2)

theorem gap_cost44_nonneg (p : 0<ν) : 0≤gapCost44 ν := by
  have := force_gap_cost_nonneg p
  unfold gapCost44
  positivity

theorem delta44_row (l : S) :
    cLength (delta44 U ν ε (.inl l))≤gapCost44 ν*ε^2 := by
  let D := forceGapCost ν*ε^2*(1+1/ν)^2
  have p : 0≤D := mul_nonneg (mul_nonneg (force_gap_cost_nonneg hν) (sq_nonneg _)) (sq_nonneg _)
  have b (t : Bool) :
      cLength (fun j : S => delta44 U ν ε (.inl l) (if t then .inr j else .inl j))≤D := by
    let F := fun i j : S => ((siteMoment (gibbs n M ν 1 ε) false t i j-
      siteMoment H false t i j:ℝ):ℂ)
    have a : ReturnFrame F D := by
      intro z
      simpa only [D,mul_comm] using (energy_op_action F z).trans
        (mul_le_mul_of_nonneg_right (site_gap_op hν he hs false t) (coeff_nonneg z))
    change cLength (F l)≤D
    exact return_frame_column (return_frame_flip p a) l
  have q := pow_le_pow_left₀ (coeff_nonneg _) (b false) 2
  have r := pow_le_pow_left₀ (coeff_nonneg _) (b true) 2
  rw [c_length_sq,cMass] at q r
  rw [show gapCost44 ν*ε^2=2*D by unfold D gapCost44; ring]
  apply (sq_le_sq₀ (coeff_nonneg _) (by positivity)).mp
  rw [c_length_sq,cMass,Fintype.sum_sum_type]
  exact (add_le_add q r).trans (by nlinarith [sq_nonneg D])

theorem cross44_entry (Y : Rows) {K : ℝ} (k : 0≤K) (y : ReturnFrame Y K) (i l : S) :
    ‖∑ b,delta44 U ν ε (.inl l) b*Y i b‖≤gapCost44 ν*ε^2*K :=
  (return_dot_norm _ _).trans (mul_le_mul (delta44_row hν he hs l)
    (return_frame_column (return_frame_flip k y) i) (coeff_nonneg _)
    (mul_nonneg (gap_cost44_nonneg hν) (sq_nonneg _)))

end
end SlabHeat3D.EulerSum
