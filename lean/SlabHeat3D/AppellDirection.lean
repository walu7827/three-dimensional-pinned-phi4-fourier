import SlabHeat3D.SingleContraction
import SlabHeat3D.HarmonicMoments
import SlabHeat3D.TrialCombination
namespace SlabHeat3D
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false

open scoped Matrix ComplexConjugate
variable {n M : ℕ} [NeZero M] {k l L : ℕ}
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Ph" => Phase n M
local notation "T" => DegreeIndex J L
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
    (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg he hs
local notation "γ" => gibbs n M ν g ε
local notation "D" => Real.exp (chartExponent ν g (variationExponent ν g)*((L:ℝ)+1)^2)
local notation "ρ" => referenceGibbs U
local notation "v" => hartreeProfile n M hν hg he hs
local notation "TG" => Function.HasTemperateGrowth
variable {α : Type*} [DecidableEq α] {s : Finset α}

variable [Fintype α] (F : α → Phase n M →L[ℝ] ℝ)
local notation "Y" => fun i x => F i x

omit [Fintype α] in
theorem linear_label_growth (b : Finset α) : TG (fun x => labelProduct Y x b) :=
  label_product_growth (F:=Y) (fun i => (F i).hasTemperateGrowth) b

omit [Fintype α] in
theorem linear_appell_growth (m : Measure Ph) (s : Finset α) : TG (appellCoefficient m Y s) :=
  Function.HasTemperateGrowth.sum (s:=s.powerset) (fun b _ =>
    (linear_label_growth F b).mul (Function.HasTemperateGrowth.const
      (reciprocalMoment (labelMoment m Y) (s\b))))

omit [Fintype α] in
theorem linear_label_direction (b : Finset α) (x d : Ph) :
    fderiv ℝ (fun y => labelProduct Y y b) x d=
      contractOne (fun i => F i d) (labelProduct Y x) b := by
  unfold labelProduct
  rw [fderiv_finset_prod (g:=fun j => ⇑(F j)) (fun j _ => (F j).differentiableAt),
    ContinuousLinearMap.sum_apply]
  apply sum_congr rfl
  intro i _
  rw [(F i).fderiv,ContinuousLinearMap.smul_apply,smul_eq_mul,mul_comm]

theorem linear_appell_direction (m : Measure Ph) (s : Finset α) (x d : Ph) :
    fderiv ℝ (appellCoefficient m Y s) x d=
      ∑ j ∈ s,F j d*appellCoefficient m Y (s.erase j) x := by
  let r := reciprocalMoment (labelMoment m Y)
  let w := fun j => F j d
  have e : appellCoefficient m Y s=(fun y => ∑ b ∈ s.powerset,r (s\b)*labelProduct Y y b) := by
    funext y
    simp only [appellCoefficient,subsetProduct,r,mul_comm]
  rw [e,trial_sum_direction _ _ (linear_label_growth F)]
  simp_rw [linear_label_direction]
  change _=contractOne w (subsetProduct (labelProduct Y x) r) s
  rw [←contract_one_product,subsetProduct]
  exact sum_congr rfl (fun _ _ => mul_comm _ _)

end
end SlabHeat3D
