import SlabHeat3D.HistoryKernel
import SlabHeat3D.MovingWindow
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000


private theorem swap_two_integrals {K : Type} [MeasurableSpace K]
    (μ σ : Measure ℝ) (ρ : Measure K) [IsFiniteMeasure μ] [IsFiniteMeasure σ] [IsFiniteMeasure ρ]
    (H : ℝ → ℝ → K → ℂ)
    (m : Measurable (fun z : (ℝ × ℝ) × K => H z.1.1 z.1.2 z.2))
    (C : ℝ) (b : ∀ l X k,‖H l X k‖≤C) :
    (∫ l,∫ X,∫ k,H l X k ∂ρ ∂σ ∂μ)=(∫ X,∫ k,∫ l,H l X k ∂μ ∂ρ ∂σ) := by
  have a : Measurable (fun z : ℝ × ℝ => ∫ k,H z.1 z.2 k ∂ρ) :=
    measurable_slice ρ (f := fun (z : ℝ × ℝ) k => H z.1 z.2 k) m
  have i : Integrable (fun z : ℝ × ℝ => ∫ k,H z.1 z.2 k ∂ρ) (μ.prod σ) :=
    Integrable.of_bound a.aestronglyMeasurable (C*ρ.real Set.univ) (Eventually.of_forall fun z =>
      norm_integral_le_of_norm_le_const (Eventually.of_forall (b z.1 z.2)))
  rw [integral_integral_swap (f := fun l X => ∫ k,H l X k ∂ρ) i]
  apply integral_congr_ae
  refine Eventually.of_forall fun X => ?_
  have d : Measurable (fun z : ℝ × K => H z.1 X z.2) :=
    m.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
  exact integral_integral_swap (f := fun l k => H l X k)
    (Integrable.of_bound d.aestronglyMeasurable C (Eventually.of_forall fun z => b z.1 X z.2))

/-- The two Fubini steps in R6 §5 with the actual regular resonance
measure. Both the frequency law and the bounded time interval are finite. -/
theorem history_swap {ν : ℝ} (p : 0<ν) (ℓ : ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ]
    {F G : ℝ → ℝ → ℂ} (mf : Measurable (Function.uncurry F)) (mg : Measurable (Function.uncurry G))
    (bf : ∀ z u,‖F z u‖≤1) (bg : ∀ z u,‖G z u‖≤1) :
    (∫ l,(∫ X in (0:ℝ)..1,regularCollisionForm ν p
      (fun w => faceRead ν ℓ X w true (F l)) (fun w => faceRead ν ℓ X w false (G l))) ∂μ)=
    (9*(π:ℂ)/16)*(∫ X in Set.Ioc (0:ℝ) 1,
      ∫ k,(∫ l,historyKernel ν ℓ X (F l) (G l) k ∂μ)
        ∂(regularResonance ν p : Measure FreeWaves)) := by
  obtain ⟨C,b⟩ := history_kernel_bound p
  let H := fun l X k => historyKernel ν ℓ X (F l) (G l) k
  have m : Measurable (fun z : (ℝ × ℝ) × FreeWaves => H z.1.1 z.1.2 z.2) := by
    apply history_kernel_measurable p ℓ measurable_fst.snd measurable_snd
    · exact mf.comp (measurable_fst.fst.fst.prodMk measurable_snd)
    · exact mg.comp (measurable_fst.fst.fst.prodMk measurable_snd)
    · exact fun _ => bf _
    · exact fun _ => bg _
  have e := swap_two_integrals μ (volume.restrict (Set.Ioc (0:ℝ) 1))
    (regularResonance ν p : Measure FreeWaves) H m C (fun l X => b ℓ X _ _ (bf l) (bg l))
  simp_rw [intervalIntegral.integral_of_le zero_le_one,regularCollisionForm,integral_const_mul]
  exact congrArg ((9*(π:ℂ)/16)*·) e

end
end SlabHeat3D
