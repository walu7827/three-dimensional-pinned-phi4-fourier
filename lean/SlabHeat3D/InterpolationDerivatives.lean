import SlabHeat3D.RawGramOperator
namespace SlabHeat3D
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false

local notation "W" => Set.Icc (0:ℝ) 1

/-- Both derivatives on the closed Gibbs interpolation interval.
At the endpoints all derivative statements are one-sided. -/
def TwiceAlong (f d e : ℝ → ℝ) : Prop :=
  ∀ t ∈ W,HasDerivWithinAt f (d t) W t ∧ HasDerivWithinAt d (e t) W t

variable {f d e g : ℝ → ℝ}

theorem twice_along_congr (a : TwiceAlong f d e) (h : Set.EqOn g f W) :
    TwiceAlong g d e := by
  intro t ht
  exact ⟨(a t ht).1.congr h (h ht),(a t ht).2⟩

theorem twice_along_values (a : TwiceAlong f d e) :
    Set.EqOn (derivWithin f W) d W ∧ Set.EqOn (iteratedDerivWithin 2 f W) e W := by
  have u := uniqueDiffOn_Icc (show (0:ℝ)<1 by norm_num)
  have b : Set.EqOn (derivWithin f W) d W := fun t ht => (a t ht).1.derivWithin (u t ht)
  refine ⟨b,fun t ht => ?_⟩
  rw [iteratedDerivWithin_succ,iteratedDerivWithin_one,derivWithin_congr b (b ht)]
  exact (a t ht).2.derivWithin (u t ht)

theorem twice_along_canonical (a : TwiceAlong f d e) :
    TwiceAlong f (derivWithin f W) (iteratedDerivWithin 2 f W) := by
  obtain ⟨b,c⟩ := twice_along_values a
  intro t ht
  rw [b ht,c ht]
  exact ⟨(a t ht).1,(a t ht).2.congr b (b ht)⟩

theorem twice_along_sum {ι : Type*} (s : Finset ι) (f d e : ι → ℝ → ℝ)
    (a : ∀ i ∈ s,TwiceAlong (f i) (d i) (e i)) :
    TwiceAlong (fun t => ∑ i ∈ s,f i t) (fun t => ∑ i ∈ s,d i t)
      (fun t => ∑ i ∈ s,e i t) := by
  intro t ht
  exact ⟨HasDerivWithinAt.fun_sum (fun i hi => (a i hi t ht).1),
    HasDerivWithinAt.fun_sum (fun i hi => (a i hi t ht).2)⟩

end
end SlabHeat3D
