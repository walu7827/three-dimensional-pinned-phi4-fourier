import SlabHeat3D.ReferenceTimePair
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
open Matrix
open scoped Matrix MatrixOrder
variable {n : ℕ}
local notation "N" => Fin (n+1)
variable {M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "I" => Site n M
local notation "oneSpring" => (by norm_num : (0:ℝ)≤1)
local notation "Mat" => Matrix J J ℂ
local notation "RM" => Matrix J J ℝ
local notation "Root" => Matrix I I ℝ
local notation "V" => slabVolume n M
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν oneSpring he hs
local notation "K" => physicalHartree n M hν oneSpring he hs
local notation "Ph" => Phase n M
local notation "ρ" => referenceGibbs U
local notation "vH" => hartreeProfile n M hν oneSpring he hs
open ProbabilityTheory
local notation "Ω" => PreparedSample n M
local notation "μ" => Measure.prod ρ (bathLaw M)
local notation "TG" => Function.HasTemperateGrowth
local notation "D" => decodeEnergy U⁻¹

private theorem quadratic_fixed_domain {t b : ℝ} (ht : 0<t) (hb : t≤b) :
    timeQuadratic U K t=
      ∫ z,recordTimeWeight t z*quadraticKernel U K z ∂quarticTimes b := by
  letI : SFinite outerTimes := by unfold outerTimes positiveTimes; infer_instance
  let A := Set.Ioc 0 t ×ˢ (Set.univ : Set (ℝ × ℝ))
  have m : MeasurableSet A := measurableSet_Ioc.prod MeasurableSet.univ
  have r : quarticTimes t=(quarticTimes b).restrict A := by
    unfold quarticTimes A
    rw [←Measure.prod_restrict,Measure.restrict_univ,
      Measure.restrict_restrict_of_subset (Set.Ioc_subset_Ioc_right hb)]
  rw [timeQuadratic,r,←integral_indicator m]
  apply integral_congr_ae
  filter_upwards [record_times_nonneg b,show ∀ᵐ z ∂quarticTimes b,0<z.1 from
    Measure.quasiMeasurePreserving_fst.ae
      ((ae_restrict_mem measurableSet_Ioc).mono fun _ h => h.1)] with z hz h
  by_cases l : z.1≤t
  · exact Set.indicator_of_mem (show z ∈ A from ⟨⟨h,l⟩,trivial⟩) _
  · have e : 1≤|z.1+(z.2.1+z.2.2)|/t := (one_le_div ht).2
      (le_trans (by linarith [hz.2.1,hz.2.2]) (le_abs_self _))
    rw [Set.indicator_of_notMem (show z ∉ A from fun p => l p.1.2)]
    simp [recordTimeWeight,recordTent,max_eq_left (sub_nonpos.mpr e)]

theorem quadratic_window_integrable {a b : ℝ} (ha : 0<a) (hab : a≤b) (z : ℝ) :
    IntervalIntegrable (fun t => (recordWeight z t:ℂ)*timeQuadratic U K t) volume a b := by
  have i := quadratic_kernel_integrable (n:=n) (M:=M) hν he hs b
  have h : ContinuousOn (timeQuadratic U K) (Set.Icc a b) := by
    refine ContinuousOn.congr (f:=fun t => ∫ w,recordTimeWeight t w*quadraticKernel U K w
      ∂quarticTimes b) ?_ (fun t ht => quadratic_fixed_domain hν he hs (ha.trans_le ht.1) ht.2)
    refine continuousOn_of_dominated (fun t _ => ?_) (fun t ht => ?_) i.norm ?_
    · have m : Measurable (recordTimeWeight t) := by unfold recordTimeWeight recordTent; fun_prop
      exact m.aestronglyMeasurable.mul i.aestronglyMeasurable
    · exact ae_of_all _ fun w => by
        have p := tent_range (ha.trans_le ht.1) (w.1+(w.2.1+w.2.2))
        simp only [recordTimeWeight,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg p.1]
        exact mul_le_of_le_one_left (norm_nonneg _) p.2
    · exact ae_of_all _ fun w => by
        have p : ∀ t ∈ Set.Icc a b,t≠0 := fun t ht => (ha.trans_le ht.1).ne'
        unfold recordTimeWeight recordTent
        fun_prop (disch:=aesop)
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le hab]
  exact ((Complex.continuous_ofReal.comp (record_weight_cont z)).continuousOn).mul h

end
end SlabHeat3D
