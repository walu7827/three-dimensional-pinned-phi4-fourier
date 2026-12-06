import SlabHeat3D.ReturnOrthogonal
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
local notation "Ph" => Phase n M
local notation "Quad" => J → J → ℂ
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4) (hn : 0<n)
local notation "unitSpring" => (zero_le_one : (0:ℝ)≤1)
local notation "W" => hartreeEnergyRoot n M hν unitSpring he hs
local notation "ρ" => referenceGibbs W
local notation "C" => hartreeProfile n M hν unitSpring he hs
local notation "Root" => Matrix I I ℝ
local notation "qrow" => (fun i : I => energyTestRow W (siteTestRow i))
open ProbabilityTheory

/-- Hessian of the position Wick sum with coefficients d, in energy coordinates. -/
def returnSiteMatrix (U : Root) (d : I → ℂ) : Quad := fun a b =>
  ∑ i,2*d i*(energyTestRow U (siteTestRow i) a:ℂ)*energyTestRow U (siteTestRow i) b

theorem return_site_sym (U : Root) (d : I → ℂ) (a b : J) :
    returnSiteMatrix U d a b=returnSiteMatrix U d b a :=
  sum_congr rfl fun _ _ => by ring

theorem return_site_matrix_pair (U : Root) (d : I → ℂ) (v w : J → ℝ) :
    forcePair (returnSiteMatrix U d) v w=
      ∑ i,2*d i*((energyTestRow U (siteTestRow i) ⬝ᵥ v:ℝ):ℂ)*
        ((energyTestRow U (siteTestRow i) ⬝ᵥ w:ℝ):ℂ) := by
  simp only [forcePair,cPair,returnSiteMatrix,dotProduct,Complex.ofReal_sum,Complex.ofReal_mul,
    mul_sum,sum_mul]
  conv_lhs => enter [2,a]; rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring

theorem return_site_wick (d : I → ℂ) (x : Ph) :
    energyAppellTensor W ρ (halfSlots (returnSiteMatrix W d)) x=
      ∑ i,d i*((x.1 i^2-C i:ℝ):ℂ) := by
  let A := returnSiteMatrix W d
  have v (i : I) : qrow i ⬝ᵥ energyChart W x=x.1 i := by
    rw [←chart_read_value,site_read hν he hs]
  have tr : (∑ a,A a a)=∑ i,2*d i*(C i:ℂ) := by
    unfold A returnSiteMatrix
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [←site_record_variance hν he hs i]
    simp only [dotProduct,Complex.ofReal_sum,Complex.ofReal_mul,mul_sum,mul_assoc]
  have f : wickTwo A (energyChart W x)=
      (1/2:ℂ)*(forcePair A (energyChart W x) (energyChart W x)-∑ a,A a a) := by
    simp only [wickTwo,mul_sub,mul_ite,mul_one,mul_zero,sum_sub_distrib,sum_ite_eq,
      Finset.mem_univ,ite_true,forcePair,cPair]
    congr 2
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
  rw [harmonic_two_tensor hν unitSpring he hs]
  change wickTwo A (energyChart W x)=_
  rw [f,tr]
  unfold A
  rw [return_site_matrix_pair]
  simp_rw [v]
  rw [←sum_sub_distrib,mul_sum]
  exact sum_congr rfl fun i _ => by push_cast; ring

end
end SlabHeat3D
