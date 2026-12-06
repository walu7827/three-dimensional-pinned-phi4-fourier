import SlabHeat3D.ReturnWindow
import SlabHeat3D.FourthReduction
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open scoped Matrix Interval
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "I" => Site n M
local notation "Quad" => J → J → ℂ
local notation "Root" => Matrix I I ℝ
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "unitSpring" => (zero_le_one : (0:ℝ)≤1)
local notation "W" => hartreeEnergyRoot n M hν unitSpring he hs
local notation "G" => gibbs n M ν 1 ε

def cutReturn (U : Root) (A : Quad) (T L ξ : ℝ) :=
  fourthWick U (integratedHessian (Ioc L T) (fourthOutput U A) ξ)

theorem return_cut_split (U : Root) (A : Quad) {L T : ℝ} (p : 0≤L) (ξ : ℝ) :
    cutReturn U A T 0 ξ=cutReturn U A (min L T) 0 ξ+cutReturn U A T L ξ := by
  unfold cutReturn
  rw [←fourth_wick_add]
  apply congrArg (fourthWick U)
  funext a b
  simp only [integratedHessian,Pi.add_apply]
  rcases le_total L T with q|q
  · have c := (phase_cont ξ).mul (fourth_output_cont U A a b)
    rw [min_eq_left q,←intervalIntegral.integral_of_le (p.trans q),
      ←intervalIntegral.integral_of_le p,←intervalIntegral.integral_of_le q]
    exact (intervalIntegral.integral_add_adjacent_intervals (c.intervalIntegrable 0 L)
      (c.intervalIntegrable L T)).symm
  · rw [min_eq_right q,Set.Ioc_eq_empty (not_lt_of_ge q),setIntegral_empty,add_zero]

/-- Error in (115) when only the integral up to min(L,T) of the
fourth-input Hessian is kept. The source still runs up to T. -/
def shortReturnError (U : Root) (ν ε B L : ℝ) (A : ℝ → Quad) (b : ℝ → ℂ) (η : ℝ) :=
  let T := B*n
  let ξ := η/n
  let read := sourceRead (n:=n) (M:=M) ν 1 ε T ξ
  b η*(read (fourthWick U (fullReturnHessian U (A η) T ξ))-
    read (cutReturn U (A η) (min L T) 0 ξ))

theorem return_error_split (hn : 0<n) {B L : ℝ} (hb : 0≤B) (p : 0≤L)
    (A : ℝ → Quad) (b : ℝ → ℂ) (η : ℝ) :
    shortReturnError W ν ε B L A b η=fourthSourceError W ν ε B A b η+
      b η*sourceRead ν 1 ε (B*n) (η/n) (cutReturn W (A η) (B*n) L (η/n)) := by
  have m (T L : ℝ) : MemLp (cutReturn W (A η) T L (η/n)) 2 G :=
    temperate_complex_mem hν unitSpring he (phase_polys_growth (wick_tensor_mem _ _ _))
  have a := source_read_sub hν unitSpring he hn (η/n) (by positivity : 0≤B*n)
    (m (B*n) 0) (m (min L (B*n)) 0)
  have e : cutReturn W (A η) (B*n) 0 (η/n)-cutReturn W (A η) (min L (B*n)) 0 (η/n)=
      cutReturn W (A η) (B*n) L (η/n) := by
    rw [return_cut_split W (A η) p,add_sub_cancel_left]
  rw [e] at a
  rw [a]
  unfold shortReturnError fourthSourceError
  dsimp only [cutReturn]
  ring

end
end SlabHeat3D
