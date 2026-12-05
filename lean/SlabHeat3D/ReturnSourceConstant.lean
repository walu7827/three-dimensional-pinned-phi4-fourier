import SlabHeat3D.SourceReadTime
import SlabHeat3D.ReversedEndpoints
namespace SlabHeat3D
open Finset MeasureTheory Set Filter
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

include hν he in
theorem return_sigma_mean : (∫ x : Ph,sigma x.2 ∂G)=0 := by
  letI := gibbs_probability (n:=n) (M:=M) hν unitSpring he
  have a (i : I) : Integrable (fun x : Ph => x.2 i^2) G :=
    (physical_temperate_integrable hν unitSpring he ((phase_momentum_temperate i).pow 2)).1
  have b (i : I) : Integrable (fun x : Ph => x.2 i^2-1) G := (a i).sub (integrable_const _)
  have k (f : Face M → I) : (∫ x : Ph,∑ j,(x.2 (f j)^2-1) ∂G)=0 := by
    rw [integral_finset_sum _ (fun j _ => b (f j))]
    exact sum_eq_zero fun j _ => by rw [integral_sub (a _) (integrable_const _),
      gibbs_momentum_unit hν unitSpring he,integral_const,probReal_univ,one_smul,sub_self]
  unfold sigma
  rw [integral_div,integral_sub (integrable_finset_sum _ (fun j _ => b (left j)))
    (integrable_finset_sum _ (fun j _ => b (right j))),k,k,sub_self,zero_div]

include hν he hn in
theorem return_source_constant {T : ℝ} (ht : 0≤T) (ξ : ℝ) (z : ℂ) :
    sourceRead (n:=n) (M:=M) ν 1 ε T ξ (fun _ => z)=0 := by
  letI := gibbs_probability (n:=n) (M:=M) hν unitSpring he
  have h (t : ℝ) (a : 0≤t) : (∫ x : Ph,trueSource ν 1 ε t x ∂G)=0 := by
    have k := reversed_real_pair (M:=M) hν unitSpring he hn
      (measurable_const (a:=(1:ℝ))) (memLp_const _) a
    simp only [mul_one,microPair,preparedLaw] at k
    rw [k,integral_fun_fst (fun x : Ph => sigma x.2),return_sigma_mean hν he,smul_zero]
  rw [source_read_time hν unitSpring he hn ξ ht (memLp_const _),
    intervalIntegral.integral_of_le ht]
  suffices a : (∫ t in Ioc 0 T,portPhase ξ t*truePair ν 1 ε (fun _ : Ph => z) t)=0 by
    rw [a,zero_div]
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t a
  rw [truePair,integral_mul_const,integral_complex_ofReal,h t a.1.le,Complex.ofReal_zero,
    zero_mul,mul_zero]
  rfl

end
end SlabHeat3D
