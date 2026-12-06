import SlabHeat3D.CollisionPolarWidth
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000


private theorem same_sign_pair (s : MorseVariable) (hs : ∀ i,s i^2=1) :
    ∃ i : Fin 3,s (i.succAbove 0)=s (i.succAbove 1) := by
  by_cases a : s 1=s 2
  · exact ⟨0,a⟩
  by_cases b : s 0=s 2
  · exact ⟨1,b⟩
  refine ⟨2,show s 0=s 1 from ?_⟩
  have d := sq_eq_one_iff.mp (hs 0)
  have e := sq_eq_one_iff.mp (hs 1)
  have f := sq_eq_one_iff.mp (hs 2)
  grind

/-- R6 before (54). Integrate the two equal signs first. The remaining
coordinate ranges over an interval of length 2r, also for indefinite Q. -/
theorem collision_square_width {η r : ℝ} (h : 0<η) (hr : 0<r)
    (s : MorseVariable) (hs : ∀ i,s i^2=1) (b : ℝ) :
    (∫⁻ y in Metric.ball (0:MorseVariable) r,
      ENNReal.ofReal (poissonWidth η (morseSquare s y+b)))≤
      (ENNReal.ofReal (π- -π)*2)*ENNReal.ofReal r := by
  obtain ⟨i,e⟩ := same_sign_pair s hs
  let a := s (i.succAbove 0)
  let D := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) i
  let F := fun z : ℝ × (Fin 2 → ℝ) =>
    ENNReal.ofReal (poissonWidth η (a*(z.2 0^2+z.2 1^2)+(s i*z.1^2+b)))
  have m : Measurable F := by
    unfold F
    apply Measurable.ennreal_ofReal
    apply (poissonWidth_continuous h).measurable.comp
    fun_prop
  have idn (y : MorseVariable) :
      ENNReal.ofReal (poissonWidth η (morseSquare s y+b))=F (D y) := by
    change _=ENNReal.ofReal (poissonWidth η
      (s (i.succAbove 0)*(y (i.succAbove 0)^2+y (i.succAbove 1)^2)+(s i*y i^2+b)))
    unfold morseSquare
    rw [Fin.sum_univ_succAbove _ i,Fin.sum_univ_two,←e]
    ring_nf
  have sub : Metric.ball (0:MorseVariable) r ⊆ D ⁻¹' (Set.Ioo (-r) r ×ˢ Set.univ) := by
    intro y hy
    have l := (pi_norm_lt_iff hr).mp (show ‖y‖<r by simpa using hy) i
    exact ⟨abs_lt.mp (by simpa using l : |y i|<r),trivial⟩
  simp_rw [idn]
  apply (lintegral_mono_set sub).trans
  rw [(volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) i).setLIntegral_comp_preimage
    (measurableSet_Ioo.prod MeasurableSet.univ) m,Measure.volume_eq_prod,
    setLIntegral_prod F m.aemeasurable]
  have fiber (t : ℝ) : (∫⁻ u in Set.univ,F (t,u))≤ENNReal.ofReal (π- -π) := by
    rw [setLIntegral_univ]
    have q := collision_plane_width h (hs (i.succAbove 0)) (s i*t^2+b)
    rw [←(volume_preserving_finTwoArrow ℝ).lintegral_comp_emb
      MeasurableEquiv.finTwoArrow.measurableEmbedding] at q
    exact q
  apply (lintegral_mono fiber).trans
  rw [setLIntegral_const,Real.volume_Ioo,show r- -r=2*r by ring,
    ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2)]
  simp [mul_assoc]

end
end SlabHeat3D
