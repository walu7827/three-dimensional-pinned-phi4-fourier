import SlabHeat3D.ReturnSourceBound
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
local notation "I" => Site n M
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4) (hn : 0<n)
local notation "unitSpring" => (zero_le_one : (0:ℝ)≤1)
local notation "W" => hartreeEnergyRoot n M hν unitSpring he hs
open ProbabilityTheory

/-- A common integrable first moment suffices, even for the moving
density in (88). Keep the minimum until after frequency integration. -/
def returnWeight (K : ℝ) (w : ℝ → ℝ) (n : ℕ) (η : ℝ) :=
  K*w η*min 1 ((1+|η|)/n)

theorem return_weight_limit {w : ℝ → ℝ} (iw : Integrable w) (pw : ∀ η,0≤w η)
    {K : ℝ} (pk : 0≤K) :
    (∀ n,Integrable (returnWeight K w n)) ∧
    Tendsto (fun n => ∫ η,returnWeight K w n η) atTop (𝓝 0) := by
  have c (n : ℕ) : Continuous (fun η : ℝ => min 1 ((1+|η|)/n)) := by fun_prop
  have m (n) : AEStronglyMeasurable (returnWeight K w n) volume :=
    (iw.const_mul K).aestronglyMeasurable.mul (c n).aestronglyMeasurable
  have b (n) : ∀ᵐ η ∂volume,‖returnWeight K w n η‖≤K*w η := by
    filter_upwards with η
    have h := pw η
    unfold returnWeight
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0≤K*w η*min 1 ((1+|η|)/n))]
    exact mul_le_of_le_one_right (by positivity) (min_le_left _ _)
  refine ⟨fun n => (iw.const_mul K).mono' (m n) (b n),?_⟩
  rw [←show (∫ _η : ℝ,(0:ℝ))=0 by simp]
  refine tendsto_integral_of_dominated_convergence _ m (iw.const_mul K) b ?_
  filter_upwards with η
  have h : Tendsto (fun n : ℕ => (1+|η|)/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  simpa [returnWeight] using ((tendsto_const_nhds (x:=(1:ℝ))).min h).const_mul (K*w η)

def returnAverageCost (ν L D₀ : ℝ) :=
  Real.sqrt L*returnTimeCost ν*D₀*(1+L)*Real.sqrt (returnStaticCost ν)

include hn in
theorem return_weight_bound {d : I → ℂ} {L K : ℝ} (hl : 0≤L) (hk : 0≤K)
    (η : ℝ) (hd : ∀ i,‖d i‖≤K*min 1 ((1+|η|)/n))
    {w : ℝ → ℝ} {b : ℂ} (bw : ‖b‖*(1+|η|)≤w η) :
    ‖b*returnRead W ν ε (L*n) (η/n) d‖≤returnWeight (returnAverageCost ν L K) w n η := by
  have p : 0≤returnTimeCost ν := by unfold returnTimeCost; positivity
  rw [norm_mul]
  refine (mul_le_mul_of_nonneg_left (return_read_bound hν he hs hn (by positivity) hd hl η)
    (norm_nonneg b)).trans ?_
  have a : 1+|η| *L≤(1+L)*(1+|η|) := by linarith [abs_nonneg η]
  apply le_trans (b:=returnAverageCost ν L K*(‖b‖*(1+|η|))*min 1 ((1+|η|)/n))
  · have t := mul_le_mul_of_nonneg_left a
      (show 0≤‖b‖*Real.sqrt L*returnTimeCost ν*K*min 1 ((1+|η|)/n)*Real.sqrt (returnStaticCost ν)
        by positivity)
    unfold returnAverageCost
    linarith
  · unfold returnWeight returnAverageCost
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left bw (by positivity)) (by positivity)

end
end SlabHeat3D
