import SlabHeat3D.FourthIntegrated
import SlabHeat3D.ReturnAverage
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open scoped Interval ContDiff
open scoped Matrix
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "I" => Site n M
local notation "Quad" => J → J → ℂ
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4) (hn : 0<n)
local notation "unitSpring" => (zero_le_one : (0:ℝ)≤1)
local notation "W" => hartreeEnergyRoot n M hν unitSpring he hs
local notation "G" => gibbs n M ν 1 ε
local notation "Root" => Matrix I I ℝ
open ProbabilityTheory

/-- The error made in the integrand of (115) by keeping just the
four-leg input. Both terms use the original Gibbs temperature source. -/
def fourthSourceError (U : Root) (ν ε L : ℝ) (A : ℝ → Quad) (b : ℝ → ℂ) (η : ℝ) :=
  let ξ := η/n
  let T := L*n
  let read := sourceRead (n:=n) (M:=M) ν 1 ε T ξ
  b η * (read (fourthWick U (fullReturnHessian U (A η) T ξ)) -
    read (fourthWick U (integratedHessian (Ioc 0 T) (fourthOutput U (A η)) ξ)))

include hn in
theorem fourth_source_error {L : ℝ} (hl : 0≤L) (A : ℝ → Quad) (b : ℝ → ℂ) :
    fourthSourceError W ν ε L A b=returnContribution W ν ε L A b := by
  have m (K : Quad) : MemLp (fourthWick W K) 2 G :=
    temperate_complex_mem hν unitSpring he (phase_polys_growth (wick_tensor_mem _ _ _))
  funext η
  simp only [fourthSourceError,returnContribution,returnRead,fullReturnHessian]
  rw [←source_read_sub hν unitSpring he hn (η/n) (by positivity : 0≤L*n) (m _) (m _),
    fourth_wick_add,add_sub_cancel_left]

end
end SlabHeat3D
