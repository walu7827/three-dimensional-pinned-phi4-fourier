import SlabHeat3D.ReferenceNormalBlock
namespace SlabHeat3D
open Finset MeasureTheory ProbabilityTheory Filter Set
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Interval Real Topology NNReal ENNReal InnerProductSpace ProbabilityTheory Matrix
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "Ph" => Phase n M
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg he hs
local notation "ρ" => referenceGibbs U

theorem two_label_centered {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (F : Fin 2 → X → ℝ) (z : ∀ i,(∫ x,F i x ∂μ)=0) (x : X) :
    appellCoefficient μ F univ x=F 0 x*F 1 x-(∫ y,F 0 y*F 1 y ∂μ) := by
  let a := fun s => appellCoefficient μ F s x
  have e : a ∅=1 := by
    have h := congrFun (appell_normalization μ F x) ∅
    rw [subset_product_empty] at h
    simpa [a,labelMoment,labelProduct] using h
  have p : (univ : Finset (Fin 2)).powerset={∅,{0},{1},Finset.univ} := by decide
  have h := congrFun (appell_normalization μ F x) univ
  change (∑ b ∈ Finset.univ.powerset,a b*labelMoment μ F (univ\b))=labelProduct F x univ at h
  rw [p,sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_singleton,
    e,sdiff_empty,sdiff_self,show (univ : Finset (Fin 2))\{0}={1} by decide,
    show (univ : Finset (Fin 2))\{1}={0} by decide] at h
  simp [labelMoment,labelProduct,Fin.prod_univ_two,z] at h
  change a univ=_
  linarith

theorem harmonic_two_chart (a : Fin 2 → J) (x : Ph) :
    energyAppell U ρ a x=energyChart U x (a 0)*energyChart U x (a 1)-if a 0=a 1 then 1 else 0 := by
  letI := harmonic_probability (n:=n) (M:=M) hν hg he hs
  rw [energyAppell,two_label_centered _ _ (chart_normal_block hν hg he hs a).zero,
    chart_normal_pair hν hg he hs,single_dotProduct,one_mul,Pi.single_apply]

theorem harmonic_two_tensor (H : J → J → ℂ) :
    energyAppellTensor U ρ (halfSlots H)=fun x => wickTwo H (energyChart U x) := by
  funext x
  rw [energyAppellTensor,←Equiv.sum_comp (finTwoArrowEquiv J).symm,Fintype.sum_prod_type]
  simp only [harmonic_two_chart,Complex.ofReal_sub,Complex.ofReal_mul,apply_ite Complex.ofReal,
    Complex.ofReal_one,Complex.ofReal_zero,wickTwo,mul_sum,halfSlots]
  apply sum_congr rfl; intro a _
  apply sum_congr rfl; intro b _
  change _*((1/2:ℂ)*H a b)=_
  rw [mul_comm, mul_assoc]
  rfl

end
end SlabHeat3D
