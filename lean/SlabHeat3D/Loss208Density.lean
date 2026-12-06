import SlabHeat3D.Loss208Marginal
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

open scoped Real NNReal ENNReal ComplexConjugate
variable {ν : ℝ} (p : 0<ν)
local notation "ω" => fun k : SlabWave => bareFrequency ν (0,k)
local notation "ρ" => (regularResonance ν p : Measure FreeWaves)

def density208 (ν : ℝ) (k : FreeWaves) :=
  9*π/8 / (bareFrequency ν (0,k.2.1)^2*bareFrequency ν (0,k.2.2)^2*
    bareFrequency ν (0,k.1+k.2.1-k.2.2)^2)

include p in
theorem density_cont208 : Continuous (density208 ν) := by
  have w : Continuous ω := (dispersion_cont ν).comp (continuous_const.prodMk continuous_id)
  have d (k) := (bare_frequency_pos p (0,k)).ne'
  exact continuous_const.div
    ((((w.comp continuous_snd.fst).pow 2).mul ((w.comp continuous_snd.snd).pow 2)).mul
      ((w.comp ((continuous_fst.add continuous_snd.fst).sub continuous_snd.snd)).pow 2))
    (fun k => mul_ne_zero (mul_ne_zero (pow_ne_zero _ (d _)) (pow_ne_zero _ (d _))) (pow_ne_zero _ (d _)))

include p in
theorem density_pos208 (k : FreeWaves) : 0<density208 ν k := by
  unfold density208
  exact div_pos (by positivity) (mul_pos (mul_pos (sq_pos_of_pos (bare_frequency_pos p _))
    (sq_pos_of_pos (bare_frequency_pos p _))) (sq_pos_of_pos (bare_frequency_pos p _)))

include p in
theorem real_test208 {g : SlabWave → ℝ} (c : Continuous g) :
    (∫ k,loss208 ν k*g k ∂waveLaw)=∫ k,density208 ν k*g k.1 ∂ρ := by
  apply Complex.ofReal_injective
  rw [←integral_complex_ofReal,←integral_complex_ofReal]
  have e := r23_208 p (f:=fun k => (g k:ℂ)) (Complex.continuous_ofReal.comp c)
  rw [←integral_const_mul] at e
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun k => ?_)) (e.trans
    (integral_congr_ae (Eventually.of_forall fun k => ?_)))
  · simp only [Complex.ofReal_mul,mul_comm]
  · unfold marginal208 density208
    push_cast
    ring

/-- Transfer a continuous lower bound from tested integrals to every
outer wave, as needed for the local coarea comparison following (208). -/
theorem test_order208 {a b : SlabWave → ℝ} (ca : Continuous a) (cb : Continuous b)
    (h : ∀ g : SlabWave → ℝ,Continuous g → (∀ k,0≤g k) →
      (∫ k,a k*g k ∂waveLaw)≤∫ k,b k*g k ∂waveLaw) (k : SlabWave) : a k≤b k := by
  let g := fun x => max (a x-b x) 0
  have c : Continuous g := (ca.sub cb).max continuous_const
  have i {u : SlabWave → ℝ} (d : Continuous u) : Integrable u waveLaw :=
    d.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have t := sub_nonpos.mpr (h g c (fun _ => le_max_right _ _))
  rw [←integral_sub (show Integrable (fun x => a x*g x) waveLaw from i (ca.mul c))
    (show Integrable (fun x => b x*g x) waveLaw from i (cb.mul c))] at t
  have e (x) : a x*g x-b x*g x=g x^2 := by
    unfold g
    rcases le_total (a x-b x) 0 with q|q
    · rw [max_eq_right q]; ring
    · rw [max_eq_left q]; ring
  simp_rw [e] at t
  have v := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) (i (c.pow 2))).mp
    (le_antisymm t (integral_nonneg fun _ => sq_nonneg _))
  haveI : Measure.IsOpenPosMeasure waveLaw := by unfold waveLaw waveHaar; infer_instance
  have z := sq_eq_zero_iff.mp (congrFun (Measure.eq_of_ae_eq v (c.pow 2) continuous_zero) k)
  exact sub_nonpos.mp ((le_max_left _ _).trans_eq z)

include p in
theorem loss_nonneg208 (k : SlabWave) : 0≤loss208 ν k := by
  refine test_order208 (a:=fun _ => 0) continuous_const (loss_cont208 p) ?_ k
  intro g c h
  rw [real_test208 p c]
  simp only [zero_mul,integral_zero]
  exact integral_nonneg fun x => mul_nonneg (density_pos208 p x).le (h _)

end
end SlabHeat3D.EulerSum
