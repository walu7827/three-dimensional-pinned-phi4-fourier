import SlabHeat3D.ReturnStaticPair
import SlabHeat3D.ReturnSourceConstant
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
local notation "G" => gibbs n M ν 1 ε
open ProbabilityTheory
local notation "V" => slabVolume n M

def returnFluctuation (ν ε : ℝ) (d : I → ℂ) (x : Ph) :=
  ∑ i,d i*(returnCentered ν ε i x:ℂ)

include hν he hs in
theorem return_power {d : I → ℂ} {m : ℝ} (hd : ∀ i,‖d i‖≤m) :
    testPower ν 1 ε (returnFluctuation ν ε d)≤m^2*returnStaticCost ν := by
  let F := returnFluctuation ν ε d
  let f := returnCentered (n:=n) (M:=M) ν ε
  let B := fun i j x => (conj (d i)*d j)*((f i x*f j x:ℝ):ℂ)
  have b (i j) : Integrable (B i j) G :=
    (physical_temperate_integrable hν unitSpring he
      ((return_centered_growth ν ε i).mul (return_centered_growth ν ε j))).1.ofReal.const_mul _
  have eq (x) : ((‖F x‖^2:ℝ):ℂ)=∑ i,∑ j,B i j x := by
    rw [Complex.ofReal_pow,←Complex.conj_mul']
    simp only [F,returnFluctuation,map_sum,map_mul,Complex.conj_ofReal,sum_mul,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
      unfold B f
      push_cast
      ring
  have row (i) : ‖∑ j,∫ x,B i j x ∂G‖≤m^2*returnStaticCost ν := by
    apply (norm_sum_le _ _).trans
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (return_square_row hν he hs i) (sq_nonneg m))
    rw [mul_sum]
    refine sum_le_sum fun j _ => ?_
    unfold B
    rw [integral_const_mul,integral_complex_ofReal,norm_mul,norm_mul,RCLike.norm_conj,
      Complex.norm_real,Real.norm_eq_abs,pow_two]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (hd i) (hd j) (norm_nonneg _) ((norm_nonneg _).trans (hd i))) (abs_nonneg _)
  have vp := slab_volume_pos (n:=n) (M:=M)
  have card : (Fintype.card I:ℝ)=V := by simp [slabVolume,Site,Fintype.card_prod,area,pow_two]
  rw [testPower,div_le_iff₀ vp,mul_comm]
  refine le_trans (le_abs_self _) ?_
  rw [←Real.norm_eq_abs,←Complex.norm_real,←integral_complex_ofReal]
  change ‖∫ x,((‖F x‖^2:ℝ):ℂ) ∂G‖≤_
  simp_rw [eq]
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => b i j))]
  simp_rw [integral_finset_sum _ (fun j _ => b _ j)]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun i _ => row i).trans_eq ?_)
  rw [sum_const,card_univ,nsmul_eq_mul,card]

end
end SlabHeat3D
