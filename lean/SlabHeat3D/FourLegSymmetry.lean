import SlabHeat3D.WaveConvolutionCross

/-! # Moving any pair of legs into the first two slots

Paper (proof of Proposition pr:gap): "For each cross term at fixed time,
integration of the two unused legs gives a convolution in a signed sum of
the two tested wave vectors. Up to bounded multipliers and reflections …"

`T(G₀,G₁,G₂,G₃)=∫G₀(k₀)G₁(k₁)G₂(k₂)G₃(k₀+k₁-k₂)` is unchanged by
swapping the first two legs, swapping the last two, and moving leg 2 into
slot 1 with reflections. These generate the moves needed for every pair.
-/

namespace SlabHeat3D
open MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 200000

/-- The four-leg integral on the resonance coordinates. -/
def fourLeg (G₀ G₁ G₂ G₃ : SlabWave → ℂ) : ℂ :=
  ∫ k,G₀ k.1*G₁ k.2.1*G₂ k.2.2*G₃ (k.1+k.2.1-k.2.2) ∂freeLaw

variable {G₀ G₁ G₂ G₃ : SlabWave → ℂ}

theorem fourLeg_iter (h₀ : Continuous G₀) (h₁ : Continuous G₁) (h₂ : Continuous G₂) (h₃ : Continuous G₃) :
    fourLeg G₀ G₁ G₂ G₃=∫ x,∫ y,∫ z,G₀ x*G₁ y*G₂ z*G₃ (x+y-z) ∂waveLaw ∂waveLaw ∂waveLaw := by
  unfold fourLeg freeLaw
  have c3 : Continuous (fun k : FreeWaves => G₀ k.1*G₁ k.2.1*G₂ k.2.2*G₃ (k.1+k.2.1-k.2.2)) := by fun_prop
  rw [integral_prod _ (c3.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have c2 : Continuous (fun q : SlabWave × SlabWave => G₀ x*G₁ q.1*G₂ q.2*G₃ (x+q.1-q.2)) := by fun_prop
  exact integral_prod _ (integrable_pair c2)

theorem fourLeg_swap23 (h₀ : Continuous G₀) (h₁ : Continuous G₁) (h₂ : Continuous G₂) (h₃ : Continuous G₃) :
    fourLeg G₀ G₁ G₂ G₃=fourLeg G₀ G₁ G₃ G₂ := by
  rw [fourLeg_iter h₀ h₁ h₂ h₃,fourLeg_iter h₀ h₁ h₃ h₂]
  refine integral_congr_ae (Eventually.of_forall fun x => integral_congr_ae
    (Eventually.of_forall fun y => ?_))
  dsimp only
  have := integral_sub_left_eq_self (μ:=waveLaw) (fun z => G₀ x*G₁ y*G₃ z*G₂ (x+y-z)) (x+y)
  simp only [sub_sub_cancel] at this
  rw [← this]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only; ring

theorem fourLeg_swap01 (h₀ : Continuous G₀) (h₁ : Continuous G₁) (h₂ : Continuous G₂) (h₃ : Continuous G₃) :
    fourLeg G₀ G₁ G₂ G₃=fourLeg G₁ G₀ G₂ G₃ := by
  rw [fourLeg_iter h₀ h₁ h₂ h₃,fourLeg_iter h₁ h₀ h₂ h₃]
  have c : Continuous (fun q : SlabWave × SlabWave => ∫ z,G₀ q.1*G₁ q.2*G₂ z*G₃ (q.1+q.2-z) ∂waveLaw) := by
    have cc : Continuous (fun p : (SlabWave × SlabWave) × SlabWave =>
        G₀ p.1.1*G₁ p.1.2*G₂ p.2*G₃ (p.1.1+p.1.2-p.2)) := by fun_prop
    have := continuous_parametric_integral_of_continuous (μ:=waveLaw)
      (f:=fun (q : SlabWave × SlabWave) (z : SlabWave) => G₀ q.1*G₁ q.2*G₂ z*G₃ (q.1+q.2-z)) cc isCompact_univ
    simpa [Measure.restrict_univ] using this
  rw [integral_integral_swap (f:=fun x y => ∫ z,G₀ x*G₁ y*G₂ z*G₃ (x+y-z) ∂waveLaw) (integrable_pair c)]
  refine integral_congr_ae (Eventually.of_forall fun y => integral_congr_ae
    (Eventually.of_forall fun x => integral_congr_ae (Eventually.of_forall fun z => ?_)))
  dsimp only; rw [add_comm y x]; ring

/-- Leg 2 moves into slot 1, both reflected. -/
theorem fourLeg_refl (h₀ : Continuous G₀) (h₁ : Continuous G₁) (h₂ : Continuous G₂) (h₃ : Continuous G₃) :
    fourLeg G₀ G₁ G₂ G₃=fourLeg G₀ (fun y => G₂ (-y)) (fun z => G₁ (-z)) G₃ := by
  rw [fourLeg_iter h₀ h₁ h₂ h₃,fourLeg_iter (G₁:=fun y => G₂ (-y)) (G₂:=fun z => G₁ (-z)) h₀
    (h₂.comp continuous_neg) (h₁.comp continuous_neg) h₃]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  -- reflect the inner variable
  have e1 (y : SlabWave) : ∫ z,G₀ x*G₂ (-y)*G₁ (-z)*G₃ (x+y-z) ∂waveLaw=
      ∫ z,G₀ x*G₂ (-y)*G₁ z*G₃ (x+y+z) ∂waveLaw := by
    rw [← integral_neg_eq_self (μ:=waveLaw)]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only; rw [neg_neg,sub_neg_eq_add]
  simp_rw [e1]
  -- reflect the outer variable
  conv_rhs => rw [← integral_neg_eq_self (μ:=waveLaw)]
  -- swap
  have cc : Continuous (fun q : SlabWave × SlabWave => G₀ x*G₂ q.1*G₁ q.2*G₃ (x+-q.1+q.2)) := by fun_prop
  have e2 : (∫ y,∫ z,G₀ x*G₂ (- -y)*G₁ z*G₃ (x+-y+z) ∂waveLaw ∂waveLaw)=
      ∫ y,∫ z,G₀ x*G₂ y*G₁ z*G₃ (x+-y+z) ∂waveLaw ∂waveLaw := by simp only [neg_neg]
  rw [e2,integral_integral_swap (f:=fun y z => G₀ x*G₂ y*G₁ z*G₃ (x+-y+z)) (integrable_pair cc)]
  refine integral_congr_ae (Eventually.of_forall fun y => integral_congr_ae
    (Eventually.of_forall fun z => ?_))
  dsimp only
  rw [show x+-z+y=x+y-z by abel]; ring

end
end SlabHeat3D
