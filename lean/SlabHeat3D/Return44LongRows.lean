import SlabHeat3D.Return44LongIntegral
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter
open scoped Matrix ComplexConjugate Topology Interval
open PacketTopology ProbabilityTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 8192

variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one he hs
local notation "Vol" => slabVolume n M

local notation "Quad" => J → J → ℂ

/-- Frequency domination in (125) needs a size threshold independent of
η. Only the Hessian norm is used here, with no approximation threshold. -/
def longRows44 (ν K : ℝ) :=
  max ((1+1/ν)^2) (max (1/ν) K*forwardCost ν 1)

theorem long_rows44_nonneg (ν K : ℝ) : 0≤longRows44 ν K :=
  (sq_nonneg _).trans (le_max_left _ _)

theorem long44_rows {A : Quad} {K : ℝ} (k : 0≤K) (a : PairBound A K) (t : ℝ) (ht : 0≤t) :
    (∀ j,ReturnFrame (native44 U A t j) (longRows44 ν K)) ∧
    ReturnFrame (cov44 U) (longRows44 ν K) := by
  have p : 0≤1/ν := by positivity
  have d := zero_le_one.trans (forward_cost_one (ν:=ν) (zero_le_one : (0:ℝ)≤1))
  have b : ReturnFrame (complexChart U) (forwardCost ν 1) :=
    row_frame_of_pair d (matrix_pair_of_action (hartree_chart_action hν he hs))
  constructor
  · intro j
    have y : ReturnFrame (fun i => fourLabelRows U A t i j) (max (1/ν) K) := by
      by_cases h : j=3
      · subst j
        exact fun z => (return_flowed_frame hν he hs k a ht z).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (coeff_nonneg z))
      have e : (fun i => fourLabelRows U A t i j)=
          fun i b => (oneCoefficientFlow U t (energyPositionRow U⁻¹ i) b:ℂ) := by
        fin_cases j <;> first | rfl | exact (h rfl).elim
      rw [e]
      have g := return_propagated_frame (n:=n) (M:=M) hν he hs ht
      simp only [return_site_row] at g
      exact fun z => (g z).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (coeff_nonneg z))
    have f := return_frame_join (p.trans (le_max_left _ _)) d y (return_frame_flip d b)
    exact fun z => (f z).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (coeff_nonneg z))
  · rw [cov44_zero hν he hs]
    have g := short_position_rows (row_approx_same Vol (sq_nonneg _)
      (row_frame_of_pair (sq_nonneg _) (native_two_time_bound hν he hs (le_refl (0:ℝ)))))
    exact fun z => (g.first z).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (coeff_nonneg z))

end
end SlabHeat3D.EulerSum
