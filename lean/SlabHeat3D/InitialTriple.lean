import SlabHeat3D.TripleGram
import SlabHeat3D.BathLagBalance
namespace SlabHeat3D
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false

open scoped Matrix
variable {n M k d l : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)

local notation "Mat" => Matrix (Site n M) (Site n M) ℝ
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg he hs

open Matrix
variable {α : Type*} [Fintype α]

def projectedLag (B : Mat) (s t : ℝ) (i j : I) :=
  initialReading B s i ⬝ᵥ initialReading B t j

theorem projection_remainder (t : α → ℝ) (i : α → I) (ht : ∀ a,0≤t a) :
    (lagMatrix U t i - of (fun a b => projectedLag U (t a) (t b) (i a) (i b))).PosSemidef := by
  let v := fun a => initialReading U (t a) (i a)
  change (lagMatrix U t i - of (fun a b => v a ⬝ᵥ v b)).PosSemidef
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨(lag_positive hν hg he hs t i).isHermitian.sub (row_gram_psd v).isHermitian,fun x => ?_⟩
  rw [star_trivial,sub_mulVec,dotProduct_sub,row_gram_form,sub_nonneg]
  simpa only [v,initialReading,lagForm,legMass,lagVector,Finset.sum_apply,Pi.smul_apply,
    smul_eq_mul,sub_zero,dotProduct,mulVec,mul_sum] using
    lag_form_lower hν hg he hs t i x univ 0 (fun a _ => ht a)

theorem stationary_three_projection (t : α → ℝ) (i : α → I) (ht : ∀ a,0≤t a) (x : α → ℝ) :
    0≤∑ a,∑ b,x a*((lagCov U (t a-t b) (i a) (i b))^3-
      (projectedLag U (t a) (t b) (i a) (i b))^3)*x b := by
  have h := triple_projection_psd (lag_positive hν hg he hs t i)
    (row_gram_psd (fun a => initialReading U (t a) (i a))) (projection_remainder hν hg he hs t i ht)
  simpa only [star_trivial,dotProduct,mulVec,mul_sum,of_apply,lagMatrix,projectedLag,mul_assoc]
    using (posSemidef_iff_dotProduct_mulVec.mp h).2 x
end
end SlabHeat3D
