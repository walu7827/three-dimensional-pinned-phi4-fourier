import SlabHeat3D.FullGradeComparison
import SlabHeat3D.LagFrame
namespace SlabHeat3D
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false

open scoped Matrix
variable {n M k d l : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "V" => slabVolume n M
local notation "Mat" => Matrix (Site n M) (Site n M) ℝ
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg he hs


/-- Entries of S(t) transpose, acting on energy coefficients. -/
def coefficientEntry (B : Mat) (t : ℝ) (a b : J) :=
  oneCoefficientFlow B t (Pi.single b 1) a

theorem coefficient_entry_apply (B : Mat) (t : ℝ) (v : J → ℝ) (a : J) :
    (∑ b,coefficientEntry B t a b*v b)=oneCoefficientFlow B t v a := by
  have e : (∑ b,v b • (Pi.single b 1 : J → ℝ))=v := by
    funext i; simp [sum_apply,Pi.single_apply,mul_ite]
  have h := congrArg (fun w => oneCoefficientFlow B t w a) e
  simpa only [map_sum,map_smul,sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm,
    coefficientEntry] using h

theorem coefficient_entry_zero (B : Mat) (a b : J) :
    coefficientEntry B 0 a b=if a=b then 1 else 0 := by
  simp [coefficientEntry,oneCoefficientFlow,Pi.single_apply]

theorem coefficient_entry_add (B : Mat) (s t : ℝ) (a b : J) :
    coefficientEntry B (s+t) a b=∑ j,coefficientEntry B s a j*coefficientEntry B t j b := by
  rw [coefficient_entry_apply]
  exact congrFun (coefficient_add B s t (Pi.single b 1)) a

theorem coefficient_entry_deriv (B : Mat) (t : ℝ) (a b : J) :
    HasDerivAt (fun s => coefficientEntry B s a b)
      (∑ i,energyDriftMatrix B i a*coefficientEntry B t i b) t :=
  (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : J => ℝ) a).hasFDerivAt.comp_hasDerivAt t
    (one_coefficient_flow_derivative B (Pi.single b 1) t)

theorem coefficient_array_contract {t : ℝ} (ht : 0≤t) :
    ArrayOperatorBound (coefficientEntry U t) 1 := by
  intro v
  simp_rw [coefficient_entry_apply]
  simpa [legMass] using coefficient_contraction hν hg he hs v ht

/-- Propagate every free coefficient leg, retaining its label. -/
def propagateSlots (B : Mat) (t : ℝ) (K : ComplexSlots J k) (a : Fin k → J) :=
  ∑ b,(tensorEntry (coefficientEntry B t) a b:ℂ)*K b

theorem propagate_contract {t : ℝ} (ht : 0≤t) (K : ComplexSlots J k) :
    cMass (propagateSlots U t K)≤cMass K := by
  simpa only [one_pow,one_mul] using array_bound_complex
    (tensor_array_bound _ (coefficient_array_contract (n:=n) (M:=M) hν hg he hs ht) k) K

theorem propagate_zero (B : Mat) (K : ComplexSlots J k) : propagateSlots B 0 K=K := by
  funext a
  have e (b : Fin k → J) : tensorEntry (coefficientEntry B 0) a b=if b=a then 1 else 0 := by
    by_cases h : b=a
    · subst b; simp [tensorEntry,coefficient_entry_zero]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    rw [if_neg h]
    exact prod_eq_zero (mem_univ i) (by rw [coefficient_entry_zero,if_neg (Ne.symm hi)])
  simp [propagateSlots,e,apply_ite Complex.ofReal,ite_mul]

end
end SlabHeat3D
