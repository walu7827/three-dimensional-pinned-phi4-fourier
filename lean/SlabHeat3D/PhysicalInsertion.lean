import SlabHeat3D.WickSumBounds
import SlabHeat3D.HarmonicDirections
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory
open scoped Matrix ComplexConjugate
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {n M k : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Ph" => Phase n M
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one he hs
local notation "H" => referenceGibbs U

variable {α : Type*} [DecidableEq α] [Fintype α]
  (F : α → Phase n M →L[ℝ] ℝ)
local notation "Y" => fun i x => F i x
local infixl:70 " ⋆ₛ " => subsetProduct

/-- The harmonic pairing rule in physical coordinates. The marked
leg contributes its covariance column, including the position block. -/
theorem physical_mark_pair (i : α) :
    markMoment i (labelMoment H Y)=
      pairContract i (fun j => F j (harmonicVector U (F i))) (labelMoment H Y) := by
  funext s
  rw [markMoment,pair_contract_value]
  by_cases hi : i ∈ s
  · rw [if_pos hi,one_mul,if_pos hi,labelMoment]
    change (∫ x,∏ j ∈ s,F j x ∂H)=_
    simp_rw [fun x => (prod_erase_mul s (fun j => F j x) hi).symm]
    change (∫ x,labelProduct Y x (s.erase i)*F i x ∂H)=_
    rw [harmonic_linear_parts hν zero_le_one he hs (F i) (linear_label_growth F _)]
    simp_rw [linear_label_direction,contractOne]
    rw [integral_finset_sum _ (fun j _ =>
      (harmonic_integrable hν zero_le_one he hs (linear_label_growth F
        ((s.erase i).erase j))).const_mul _)]
    simp only [integral_const_mul,labelMoment,labelProduct]
  simp [hi]

/-- Insertion in a Wick product subtracts every possible pairing of
the inserted label. The sum is exactly the covariance derivative. -/
theorem physical_mark_creation (s : Finset α) (i : α) (hi : i ∈ s) (x : Ph) :
    appellCoefficient H Y s x=F i x*appellCoefficient H Y (s.erase i) x-
      fderiv ℝ (appellCoefficient H Y (s.erase i)) x (harmonicVector U (F i)) := by
  letI := harmonic_probability (n:=n) (M:=M) hν zero_le_one he hs
  let A := fun b => appellCoefficient H Y b x
  let m := labelMoment H Y
  let w := fun j => F j (harmonicVector U (F i))
  have u : A ⋆ₛ m=labelProduct Y x := appell_normalization _ _ _
  have r : markMoment i A+pairContract i w A=F i x • takeLabel i A := by
    apply subset_cancel _ _ m (by simp [m,labelMoment])
    have v : markMoment i m=pairContract i w m := physical_mark_pair hν he hs F i
    have e := mark_product i A m
    rw [v,subset_product_comm A (pairContract _ _ _),pair_contract_product,
      subset_product_comm m A,←pair_contract_product i w A] at e
    rw [show (markMoment i A+pairContract i w A) ⋆ₛ m=
        markMoment i A ⋆ₛ m+pairContract i w A ⋆ₛ m by
          funext b; simp only [subsetProduct,Pi.add_apply,add_mul,sum_add_distrib],
      ←e,show (F i x • takeLabel i A) ⋆ₛ m=F i x • (takeLabel i A ⋆ₛ m) by
        funext b; simp only [subsetProduct,Pi.smul_apply,smul_eq_mul,mul_assoc,mul_sum],
      take_label_product,u]
    funext b
    by_cases h : i ∈ b
    · simp only [markMoment,takeLabel,if_pos h,one_mul,Pi.smul_apply,smul_eq_mul,labelProduct]
      exact (mul_prod_erase b (fun j => F j x) h).symm
    · simp [markMoment,takeLabel,h]
  have e := congrFun r s
  simp only [Pi.add_apply,markMoment,pair_contract_value,takeLabel,if_pos hi,one_mul,
    Pi.smul_apply,smul_eq_mul] at e
  rw [linear_appell_direction]
  exact eq_sub_of_add_eq e

theorem insert_position (i : S) (a : Fin k → J) (x : Ph) :
    energyAppell 1 H (slotCons (.inl i) a) x=
      x.1 i*energyAppell 1 H a x-fderiv ℝ (energyAppell 1 H a) x
        (harmonicVector U (siteLeg i)) := by
  letI := harmonic_probability (n:=n) (M:=M) hν zero_le_one he hs
  let b := slotCons (.inl i) a
  let L := fun r => energyLeg 1 (b r)
  have h : appellCoefficient H (fun j y => L j y) (univ.erase 0)=energyAppell 1 H a := by
    funext y
    rw [←paired_tail_map,appell_map]
    have e : b ∘ pairedTail 0=a := by rw [paired_tail_zero,slot_tail_cons]
    change energyAppell 1 H (b ∘ pairedTail 0) y=_
    rw [e]
  have e := physical_mark_creation hν he hs L univ (0 : Fin (k+1)) (mem_univ _) x
  rw [h,show L 0=siteLeg i by simp [L,b,siteLeg],site_leg_apply] at e
  exact e

end
end SlabHeat3D.EulerSum
