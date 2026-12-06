import SlabHeat3D.Mixed44Six
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192

/-- In the difference of two evaluations the full internal block
multiplies the difference of two constants. Only the six pairs survive. -/
theorem variance44_subsets (f g : Finset (Fin 4) → ℝ)
    (one : f ∅=1) (odd : ∀ b : Finset (Fin 4),Odd b.card → f b=0) (zero : g ∅=0) :
    subsetProduct f g Finset.univ=g Finset.univ+
      f {0,1}*g {2,3}+
      f {0,2}*g {1,3}+
      f {0,3}*g {1,2}+
      f {1,2}*g {0,3}+
      f {1,3}*g {0,2}+
      f {2,3}*g {0,1} := by
  have u : (Finset.univ : Finset (Fin 4))={0,1,2,3} := by decide
  rw [subsetProduct,u]
  change (∑ t ∈ (insert 0 (insert 1 (insert 2 (insert 3 ∅))) : Finset (Fin 4)).powerset,
    f t*g ({0,1,2,3} \ t))=_
  simp only [sum_powerset_insert (by decide : (0:Fin 4)∉insert 1 (insert 2 (insert 3 (∅ : Finset (Fin 4))))),
    sum_powerset_insert (by decide : (1:Fin 4)∉insert 2 (insert 3 (∅ : Finset (Fin 4)))),
    sum_powerset_insert (by decide : (2:Fin 4)∉insert 3 (∅ : Finset (Fin 4))),
    sum_powerset_insert (notMem_empty (3:Fin 4)),Finset.powerset_empty,sum_singleton]
  change ((((f ∅*g ({0,1,2,3} \ ∅)+
    f {3}*g ({0,1,2,3} \ {3}))+
    (f {2}*g ({0,1,2,3} \ {2})+
    f {2,3}*g ({0,1,2,3} \ {2,3})))+
    ((f {1}*g ({0,1,2,3} \ {1})+
    f {1,3}*g ({0,1,2,3} \ {1,3}))+
    (f {1,2}*g ({0,1,2,3} \ {1,2})+
    f {1,2,3}*g ({0,1,2,3} \ {1,2,3}))))+
    (((f {0}*g ({0,1,2,3} \ {0})+
    f {0,3}*g ({0,1,2,3} \ {0,3}))+
    (f {0,2}*g ({0,1,2,3} \ {0,2})+
    f {0,2,3}*g ({0,1,2,3} \ {0,2,3})))+
    ((f {0,1}*g ({0,1,2,3} \ {0,1})+
    f {0,1,3}*g ({0,1,2,3} \ {0,1,3}))+
    (f {0,1,2}*g ({0,1,2,3} \ {0,1,2})+
    f {0,1,2,3}*g ({0,1,2,3} \ {0,1,2,3})))))=_
  simp only [one,zero,odd {0} (by decide),
    odd {1} (by decide),
    odd {2} (by decide),
    odd {0,1,2} (by decide),
    odd {3} (by decide),
    odd {0,1,3} (by decide),
    odd {0,2,3} (by decide),
    odd {1,2,3} (by decide),
    zero_mul,sdiff_empty,sdiff_self,Finset.bot_eq_empty,show ({0,1,2,3} : Finset (Fin 4))\{0,1}={2,3} by decide,
    show ({0,1,2,3} : Finset (Fin 4))\{0,2}={1,3} by decide,
    show ({0,1,2,3} : Finset (Fin 4))\{0,3}={1,2} by decide,
    show ({0,1,2,3} : Finset (Fin 4))\{1,2}={0,3} by decide,
    show ({0,1,2,3} : Finset (Fin 4))\{1,3}={0,2} by decide,
    show ({0,1,2,3} : Finset (Fin 4))\{2,3}={0,1} by decide]
  ring

variable {α : Type*} [DecidableEq α] {Ω₀ : Type*} [MeasurableSpace Ω₀]

theorem variance44_difference (μ : Measure Ω₀) [IsProbabilityMeasure μ]
    (F : α → Ω₀ → ℝ) (x y : Ω₀) (b : Finset α) :
    subsetProduct (labelMoment μ F)
      (fun t => appellCoefficient μ F t x-appellCoefficient μ F t y) b=
      labelProduct F x b-labelProduct F y b := by
  rw [subset_product_comm]
  simp only [subsetProduct,sub_mul,sum_sub_distrib]
  exact congrArg₂ (·-·) (congrFun (appell_normalization μ F x) b)
    (congrFun (appell_normalization μ F y) b)

theorem variance44_empty (μ : Measure Ω₀) (F : α → Ω₀ → ℝ) (x y : Ω₀) :
    appellCoefficient μ F ∅ x-appellCoefficient μ F ∅ y=0 := by
  simp [appellCoefficient,subsetProduct,labelProduct]

theorem variance44_two (μ : Measure Ω₀) [IsProbabilityMeasure μ]
    (F : α → Ω₀ → ℝ) (odd : ∀ b : Finset α,Odd b.card → labelMoment μ F b=0)
    (x y : Ω₀) (i j : α) (h : i≠j) :
    appellCoefficient μ F {i,j} x-appellCoefficient μ F {i,j} y=
      F i x*F j x-F i y*F j y := by
  have e := variance44_difference μ F x y {i,j}
  let g := fun t => appellCoefficient μ F t x-appellCoefficient μ F t y
  have w : subsetProduct (labelMoment μ F) g {i,j}=g {i,j} := by
    change (∑ t ∈ (insert i (insert j (∅ : Finset α))).powerset,labelMoment μ F t*g ({i,j} \ t))=_
    rw [sum_powerset_insert (by simp [h]),sum_powerset_insert (notMem_empty j),
      sum_powerset_insert (notMem_empty j),Finset.powerset_empty,sum_singleton,sum_singleton,
      sum_singleton,sum_singleton]
    change labelMoment μ F ∅*g ({i,j} \ ∅)+labelMoment μ F {j}*g ({i,j} \ {j})+
      (labelMoment μ F {i}*g ({i,j} \ {i})+labelMoment μ F {i,j}*g ({i,j} \ {i,j}))=_
    rw [odd {i} (by simp),odd {j} (by simp),sdiff_empty,sdiff_self,Finset.bot_eq_empty,
      show g ∅=0 from variance44_empty μ F x y,show labelMoment μ F ∅=1 by simp [labelMoment] ]
    ring
  rw [w] at e
  simpa [g,labelProduct,h] using e

end
end SlabHeat3D.EulerSum
