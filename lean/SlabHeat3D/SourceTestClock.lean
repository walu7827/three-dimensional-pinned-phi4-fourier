import SlabHeat3D.SourceTimeTest
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000


/-- R12 (106) in the time test of R13 (112). The two descriptions
of the integration triangle keep n b / ℓ as the microscopic endpoint. -/
theorem source_test_clock {ℓ B N : ℝ} (hl : 0<ℓ) (hn : 0<N)
    {ψ : ℝ → ℂ} (ip : IntegrableOn ψ (Ioc 0 (ℓ*B)))
    (sp : tsupport ψ ⊆ Ioo 0 (ℓ*B)) {P : ℝ → ℂ} (c : Continuous P) :
    let A := fun t => sourceTimeTest ℓ B ψ (t/N)*P t
    let D := fun r => ψ r*(∫ t in Ioc 0 (N*r/ℓ),P t)
    IntegrableOn A (Ioi 0) ∧ IntegrableOn D (Ioc 0 (ℓ*B)) ∧
      (∫ t in Ioi 0,A t)=∫ r in Ioc 0 (ℓ*B),D r := by
  intro A D
  let μ := volume.restrict (Ioc 0 (N*B))
  let ρ := volume.restrict (Ioc 0 (ℓ*B))
  let F := fun t r => ψ r*hitBy (ℓ*(t/N)) r*P t
  have i : Integrable (Function.uncurry F) (μ.prod ρ) := by
    have m : Measurable (fun z : ℝ × ℝ => hitBy (ℓ*(z.1/N)) z.2) :=
      hit_by_measurable.comp ((measurable_const.mul (measurable_fst.div_const _)).prodMk measurable_snd)
    refine (((c.integrableOn_Ioc (a:=0) (b:=N*B)).mul_prod ip).bdd_mul
      m.aestronglyMeasurable (Eventually.of_forall fun _ => hit_by_bound _ _)).congr ?_
    filter_upwards with z
    simp only [Function.uncurry,F]
    ring
  have a : (fun t => ∫ r,F t r ∂ρ)=ᵐ[μ] A := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    unfold A F ρ
    rw [integral_mul_const,source_time_hits hl sp (div_nonneg ht.1.le hn.le)]
  have d : (fun r => ∫ t,F t r ∂μ)=ᵐ[ρ] D := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have e : (fun t => hitBy (ℓ*(t/N)) r*P t)=(Iic (N*r/ℓ)).indicator P := by
      funext t
      have v : ℓ*(t/N)≤r ↔ t≤N*r/ℓ := by
        rw [←mul_div_assoc,div_le_iff₀ hn,le_div_iff₀ hl,mul_comm ℓ t,mul_comm r N]
      by_cases h : t≤N*r/ℓ <;> simp [hitBy,v,h,Set.indicator]
    have u : N*r/ℓ≤N*B := by
      rw [div_le_iff₀ hl]
      exact (mul_le_mul_of_nonneg_left hr.2 hn.le).trans_eq (by ring)
    unfold F D μ
    simp only [mul_assoc,integral_const_mul,e]
    rw [setIntegral_indicator measurableSet_Iic,Ioc_inter_Iic,inf_eq_right.mpr u]
  have j : IntegrableOn A (Ioc 0 (N*B)) := i.integral_prod_left.congr a
  have e : A=ᵐ[volume.restrict (Ioi 0)] (Ioc 0 (N*B)).indicator A := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    by_cases h : t≤N*B
    · exact (Set.indicator_of_mem (show t ∈ Ioc 0 (N*B) from ⟨ht,h⟩) A).symm
    rw [Set.indicator_of_notMem (show t ∉ Ioc 0 (N*B) from fun v => h v.2)]
    have u : B≤t/N := (le_div_iff₀ hn).mpr (by rw [mul_comm]; exact le_of_not_ge h)
    simp only [A,source_time_stop hl sp u,zero_mul]
  refine ⟨(j.integrable_indicator measurableSet_Ioc).integrableOn.congr e.symm,
    i.integral_prod_right.congr d,?_⟩
  rw [integral_congr_ae e,setIntegral_indicator measurableSet_Ioc,
    inter_eq_right.mpr (show Ioc 0 (N*B) ⊆ Ioi 0 from fun _ h => h.1)]
  exact (integral_congr_ae a.symm).trans
    ((integral_integral_swap (f:=F) i).trans (integral_congr_ae d))

end
end SlabHeat3D
