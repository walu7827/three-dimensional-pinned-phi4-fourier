import SlabHeat3D.RecordFourier
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000


def hitBy (d r : ℝ) : ℂ := if d≤r then 1 else 0

theorem hit_by_measurable : Measurable (Function.uncurry hitBy) :=
  Measurable.ite (measurableSet_le measurable_fst measurable_snd)
    measurable_const measurable_const

theorem hit_by_bound (d r : ℝ) : ‖hitBy d r‖≤1 := by
  unfold hitBy
  split <;> simp

/-- R6 §5. A shared frequency reads the sum of the two durations.
The closed overlap also handles a hit at time zero or at the endpoint. -/
theorem impact_overlap {t d e : ℝ} (ht : 0<t) (hd : 0≤d) (he : 0≤e) :
    (∫ l,portPhase (l/t) d*portPhase (l/t) e ∂recordFrequency 1)=
      (t:ℂ)⁻¹*(∫ r in Set.Icc 0 t,hitBy d (t-r)*hitBy e r) := by
  have phase (l : ℝ) : portPhase (l/t) d*portPhase (l/t) e=portPhase (l/t) (d+e) := by
    unfold portPhase
    rw [←Complex.exp_add,mul_add,Complex.ofReal_add,add_mul]
  have step : (fun r => hitBy d (t-r)*hitBy e r)=
      (Set.Icc e (t-d)).indicator (fun _ => (1:ℂ)) := by
    funext r
    simp only [Set.indicator,Set.mem_Icc,hitBy,le_sub_comm (a := d)]
    split_ifs <;> simp_all
  have sub : Set.Icc e (t-d) ⊆ Set.Icc 0 t :=
    fun _ h => ⟨he.trans h.1,h.2.trans (sub_le_self _ hd)⟩
  simp_rw [phase]
  rw [record_fourier_unit ht,step,integral_indicator measurableSet_Icc,
    Measure.restrict_restrict measurableSet_Icc,Set.inter_eq_left.mpr sub,
    setIntegral_const,Real.volume_real_Icc,Complex.real_smul,mul_one,recordTent,
    abs_of_nonneg (add_nonneg hd he)]
  have eq : max 0 (1-(d+e)/t)=t⁻¹*max (t-d-e) 0 := by
    rw [mul_max_of_nonneg _ _ (inv_nonneg.mpr ht.le),mul_zero,max_comm]
    congr 1
    field_simp
    ring
  rw [eq,Complex.ofReal_mul,Complex.ofReal_inv]

end
end SlabHeat3D
