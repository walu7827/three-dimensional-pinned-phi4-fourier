import SlabHeat3D.WickFiltration
import SlabHeat3D.SourceTrueRead
import SlabHeat3D.HartreePerturbation
import SlabHeat3D.HartreePhysicalDrift
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open scoped Matrix ContDiff Interval
variable {n M k : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "Ph" => Phase n M
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "unitSpring" => (by norm_num : (0:ℝ)≤1)
local notation "W" => hartreeEnergyRoot n M hν unitSpring he hs
local notation "ρ" => referenceGibbs W
local notation "Y" => (fun (j : J) (x : Ph) => energyChart W x j)

local infixl:70 " ⋆ₛ " => subsetProduct

/-- Multiplication by the marked coordinate splits into the Wick
insertion and all its contractions with the remaining labelled legs. -/
theorem harmonic_creation {α : Type} [DecidableEq α] [Fintype α]
    (a : α → J) (s : Finset α) (i : α) (hi : i ∈ s) (x : Ph) :
    appellCoefficient ρ (Y ∘ a) s x=
      energyChart W x (a i)*appellCoefficient ρ (Y ∘ a) (s.erase i) x-
      ∑ j ∈ s.erase i,(if a j=a i then 1 else 0)*
        appellCoefficient ρ (Y ∘ a) ((s.erase i).erase j) x := by
  letI := harmonic_probability (n:=n) (M:=M) hν unitSpring he hs
  let A := fun b => appellCoefficient ρ (Y ∘ a) b x
  let m := labelMoment ρ (Y ∘ a)
  let z := energyChart W x (a i)
  let w := fun j => if a j=a i then (1:ℝ) else 0
  have u : A ⋆ₛ m=labelProduct (Y ∘ a) x := appell_normalization _ _ _
  have r : markMoment i A+pairContract i w A=z • takeLabel i A := by
    apply subset_cancel _ _ m (by simp [m,labelMoment])
    have v : markMoment i m=pairContract i w m := harmonic_moment_pair hν unitSpring he hs a i
    have e := mark_product i A m
    rw [v,subset_product_comm A (pairContract _ _ _),pair_contract_product,
      subset_product_comm m A,←pair_contract_product i w A] at e
    rw [show (markMoment i A+pairContract i w A) ⋆ₛ m=
        markMoment i A ⋆ₛ m+pairContract i w A ⋆ₛ m by
          funext b; simp only [subsetProduct,Pi.add_apply,add_mul,sum_add_distrib],
      ←e,show (z • takeLabel i A) ⋆ₛ m=z • (takeLabel i A ⋆ₛ m) by
        funext b; simp only [subsetProduct,Pi.smul_apply,smul_eq_mul,mul_sum,mul_assoc],
      take_label_product,u]
    funext b
    by_cases h : i ∈ b
    · simp only [markMoment,takeLabel,if_pos h,one_mul,Pi.smul_apply,smul_eq_mul,labelProduct]
      exact (mul_prod_erase b (fun j => (Y ∘ a) j x) h).symm
    · simp [markMoment,takeLabel,h]
  have e := congrFun r s
  simp only [Pi.add_apply,markMoment,pair_contract_value,takeLabel,if_pos hi,one_mul,
    Pi.smul_apply,smul_eq_mul] at e
  exact eq_sub_of_add_eq e

end
end SlabHeat3D
