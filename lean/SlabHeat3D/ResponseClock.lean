import SlabHeat3D.ResponseSymbol
import SlabHeat3D.SourceReadTime
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal Matrix SchwartzMap InnerProductSpace ComplexConjugate Interval ContDiff
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000

variable {ν ℓ : ℝ}
variable {n M : ℕ} [NeZero M]
local notation "Ph" => Phase n M
local notation "V" => slabVolume n M
variable {e : ℝ} (p : 0<ν) (he : 0≤e) (s : 3*e<ν^4) (hn : 0<n)
local notation "G" => gibbs n M ν 1 e

/-- The density of (106) in macroscopic time. The derivative is
only used at fixed board size. -/
def responseRate (ν e ℓ : ℝ) (Q : Ph → ℂ) (b : ℝ) :=
  ((n:ℝ)/ℓ) • (truePair ν 1 e Q ((n:ℝ)/ℓ*b)/(V:ℂ))

include p he hn
theorem response_rate_cont {Q : Ph → ℂ} (m : MemLp Q 2 G) :
    Continuous (responseRate ν e ℓ Q) :=
  continuous_const.smul (((reversed_trace p zero_le_one he hn m 0).1.comp
    (continuous_const.mul continuous_id')).div_const _)

/-- The phase at b is exp(iη b/ℓ), with the original upper
endpoint nb/ℓ and the true Gibbs pairing. -/
theorem response_clock (hl : 0<ℓ) {b : ℝ} (hb : 0≤b) (η : ℝ)
    {Q : Ph → ℂ} (m : MemLp Q 2 G) :
    sourceRead ν 1 e (n*b/ℓ) (η/n) Q=
      ∫ t in (0:ℝ)..b,portPhase (η/ℓ) t*responseRate ν e ℓ Q t := by
  have np : 0<(n:ℝ) := by exact_mod_cast hn
  let k := (n:ℝ)/ℓ
  have kp : 0<k := div_pos np hl
  let f := fun t => portPhase (η/n) t*truePair ν 1 e Q t/(V:ℂ)
  have eq (t : ℝ) : portPhase (η/ℓ) t*responseRate ν e ℓ Q t=k • f (k*t) := by
    have a : portPhase (η/n) (k*t)=portPhase (η/ℓ) t := by
      unfold portPhase
      rw [show η/n*(k*t)=η/ℓ*t by unfold k; field_simp]
    unfold f responseRate
    rw [a,mul_smul_comm,mul_div_assoc]
  rw [source_read_time p zero_le_one he hn _ (by positivity) m,←intervalIntegral.integral_div]
  simp_rw [eq]
  rw [intervalIntegral.integral_smul,intervalIntegral.integral_comp_mul_left f kp.ne',
    smul_smul,mul_inv_cancel₀ kp.ne',one_smul,mul_zero,show k*b=n*b/ℓ by unfold k; ring]

theorem response_primitive (hl : 0<ℓ) {b : ℝ} (hb : 0≤b)
    {Q : Ph → ℂ} (m : MemLp Q 2 G) :
    responseAtTest ν e ℓ Q b=∫ t in (0:ℝ)..b,responseRate ν e ℓ Q t := by
  simpa [responseAtTest,portPhase] using response_clock p he hn hl hb 0 m

end
end SlabHeat3D
