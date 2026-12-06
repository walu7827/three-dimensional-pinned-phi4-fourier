import SlabHeat3D.ReturnTimeBound
import SlabHeat3D.ReturnPower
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
local notation "Ph" => Phase n M
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4) (hn : 0<n)
local notation "unitSpring" => (zero_le_one : (0:ℝ)≤1)
local notation "W" => hartreeEnergyRoot n M hν unitSpring he hs
local notation "ρ" => referenceGibbs W
local notation "G" => gibbs n M ν 1 ε
local notation "C" => hartreeProfile n M hν unitSpring he hs
local notation "Root" => Matrix I I ℝ
open ProbabilityTheory

/- The quadratic Wick sum is centered in the reference law. Its
difference from the true centered sum is constant and pairs to zero. -/
include hn in
theorem return_site_source_bound {d : I → ℂ} {m T : ℝ} (hm : 0≤m) (hd : ∀ i,‖d i‖≤m)
    (ht : 0≤T) (ξ : ℝ) :
    ‖sourceRead ν 1 ε T ξ (energyAppellTensor W ρ (halfSlots (returnSiteMatrix W d)))‖≤
      Real.sqrt (T/((n:ℝ)+1))*(m*Real.sqrt (returnStaticCost ν)) := by
  letI := gibbs_probability (n:=n) (M:=M) hν unitSpring he
  let Q := energyAppellTensor W ρ (halfSlots (returnSiteMatrix W d))
  let z := ∑ i,d i*((C i-(∫ x : Ph,x.1 i^2 ∂G):ℝ):ℂ)
  have a : Q-(fun _ => -z)=returnFluctuation ν ε d := by
    funext x
    rw [Pi.sub_apply,sub_neg_eq_add]
    unfold Q z returnFluctuation
    rw [return_site_wick hν he hs,←sum_add_distrib]
    exact sum_congr rfl fun i _ => by unfold returnCentered; push_cast; ring
  have q : MemLp Q 2 G :=
    temperate_complex_mem hν unitSpring he (phase_polys_growth (wick_tensor_mem _ _ _))
  have f : MemLp (returnFluctuation ν ε d) 2 G := a ▸ q.sub (memLp_const _)
  have k := source_read_sub hν unitSpring he hn ξ ht q (memLp_const (-z))
  rw [a,return_source_constant hν he hn ht,sub_zero] at k
  change ‖sourceRead ν 1 ε T ξ Q‖≤_
  rw [←k]
  refine (source_read_bound hν unitSpring he hn ξ ht f).trans
    (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
  exact (Real.sqrt_le_sqrt (return_power hν he hs hd)).trans_eq
    (by rw [Real.sqrt_mul (sq_nonneg m),Real.sqrt_sq hm])

def returnRead (U : Root) (ν ε T ξ : ℝ) (d : I → ℂ) :=
  sourceRead ν 1 ε T ξ (energyAppellTensor U (referenceGibbs U)
    (halfSlots (returnSiteMatrix U (returnDiagonal U d T ξ))))

include hn in
theorem return_read_bound {d : I → ℂ} {m L : ℝ} (hm : 0≤m) (hd : ∀ i,‖d i‖≤m)
    (hl : 0≤L) (η : ℝ) :
    ‖returnRead W ν ε (L*n) (η/n) d‖≤
      Real.sqrt L*(returnTimeCost ν*m*(1+|η| *L)*Real.sqrt (returnStaticCost ν)) := by
  have np : (0:ℝ)<n := by exact_mod_cast hn
  have p : 0≤returnTimeCost ν := by unfold returnTimeCost; positivity
  have b (l : I) : ‖returnDiagonal W d (L*n) (η/n) l‖≤returnTimeCost ν*m*(1+|η| *L) := by
    refine (return_diagonal_bound hν he hs hm hd (by positivity) _ l).trans ?_
    rw [abs_div,abs_of_pos np,show |η| /n*(L*n)=|η| *L by field_simp]
    exact mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
  refine (return_site_source_bound hν he hs hn (by positivity) b (by positivity) _).trans ?_
  refine mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) (by positivity)
  rw [div_le_iff₀ (by positivity : (0:ℝ)<n+1)]
  linarith

end
end SlabHeat3D
