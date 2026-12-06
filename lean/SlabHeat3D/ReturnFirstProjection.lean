import SlabHeat3D.ReturnSiteMatrix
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
local notation "ρ" => referenceGibbs W
local notation "C" => hartreeProfile n M hν unitSpring he hs
local notation "qrow" => (fun i : I => energyTestRow W (siteTestRow i))
open ProbabilityTheory
local notation "e" => (fun a : J => (Pi.single a 1 : J → ℝ))

/-- The first force splits exactly into the fourth Wick rows and
the position quadratic in R12 §3. -/
theorem return_force_split {A : Quad} (sym : ∀ a b,A a b=A b a) :
    let F := energyAppellTensor W ρ (halfSlots A)
    hartreePerturbation C F-
      energyAppellTensor W ρ (halfSlots (returnSiteMatrix W (fun i => -3*forceDiagonal W F i)))=
      ∑ i : I,∑ b : J,(-A (.inr i) b) • (fun x => (returnFourth W (qrow i) (e b) x:ℂ)) := by
  intro F
  funext x
  have d (i : I) : forceDiagonal W F i=∑ b,A (.inr i) b*(qrow i b:ℂ) := by
    rw [force_diagonal_read hν he hs sym]
    unfold forcePair cPair
    rw [sum_comm]
    simp [Pi.single_apply,apply_ite,ite_mul]
  rw [Pi.sub_apply,force_site_expansion hν he hs sym,return_site_wick hν he hs]
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,←sum_neg_distrib,←sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [d,mul_sum,sum_mul,←sum_sub_distrib]
  refine sum_congr rfl fun b _ => ?_
  rw [returnFourth,site_read hν he hs,site_record_variance hν he hs,dotProduct_single,mul_one]
  push_cast
  ring

/-- This applies at both perturbations, with the actual physical
momentum derivative and no truncation of the orthogonality tests. -/
theorem return_force_projection {A : Quad} (sym : ∀ a b,A a b=A b a) :
    let F := energyAppellTensor W ρ (halfSlots A)
    IsHarmonicTwo W (hartreePerturbation C F)
      (energyAppellTensor W ρ (halfSlots (returnSiteMatrix W (fun i => -3*forceDiagonal W F i)))) := by
  intro F
  refine ⟨⟨_,rfl⟩,fun L => ?_⟩
  rw [return_force_split hν he hs sym]
  exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun b _ =>
    Submodule.smul_mem _ _ (return_fourth_orthogonal hν he hs _ _ L)

end
end SlabHeat3D
