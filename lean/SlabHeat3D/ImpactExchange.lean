import SlabHeat3D.ImpactOverlap
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000


private theorem expand_pair {ι κ : Type} [Countable ι] [Countable κ]
    (μ : Measure ℝ) [IsFiniteMeasure μ] {a : ι → ℝ} {b : κ → ℝ}
    (ha : Summable a) (hb : Summable b)
    {f : ι → ℝ → ℂ} {g : κ → ℝ → ℂ}
    (mf : ∀ i,Measurable (f i)) (mg : ∀ j,Measurable (g j))
    (bf : ∀ i x,‖f i x‖≤a i) (bg : ∀ j x,‖g j x‖≤b j) :
    (∫ x,(∑' i,f i x)*(∑' j,g j x) ∂μ)=
      ∑' k : ι × κ,∫ x,f k.1 x*g k.2 x ∂μ := by
  have pos i := (norm_nonneg _).trans (bf i 0)
  have pos' j := (norm_nonneg _).trans (bg j 0)
  have bound (k : ι × κ) x : ‖f k.1 x*g k.2 x‖≤a k.1*b k.2 := by
    rw [norm_mul]
    exact mul_le_mul (bf _ _) (bg _ _) (norm_nonneg _) (pos _)
  have h (k : ι × κ) : Integrable (fun x => f k.1 x*g k.2 x) μ :=
    Integrable.of_bound ((mf _).mul (mg _)).aestronglyMeasurable _
      (Eventually.of_forall (bound k))
  have eq (x) := tsum_mul_tsum_of_summable_norm
    (ha.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => bf i x))
    (hb.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => bg j x))
  simp_rw [eq]
  symm
  apply integral_tsum_of_summable_integral_norm h
  apply ((ha.mul_of_nonneg hb pos pos').mul_right (μ.real Set.univ)).of_nonneg_of_le
    (fun _ => integral_nonneg (fun _ => norm_nonneg _))
  intro k
  exact (le_abs_self _).trans (norm_integral_le_of_norm_le_const (μ := μ) (f := fun x => ‖f k.1 x*g k.2 x‖)
    (Eventually.of_forall (fun x => by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact bound k x)))

/-- The same absolutely convergent exchange is used for the two
atomic histories in (45) and for the two four-leg sums in (54). -/
theorem exchange_clock_pair {ι κ : Type} [Countable ι] [Countable κ]
    {t : ℝ} {a : ι → ℝ} {b : κ → ℝ} (ha : Summable a) (hb : Summable b)
    {f F : ι → ℝ → ℂ} {g G : κ → ℝ → ℂ}
    (u : ∀ i,Measurable (f i) ∧ Measurable (F i) ∧
      (∀ x,‖f i x‖≤a i) ∧ (∀ x,‖F i x‖≤a i))
    (v : ∀ j,Measurable (g j) ∧ Measurable (G j) ∧
      (∀ x,‖g j x‖≤b j) ∧ (∀ x,‖G j x‖≤b j))
    (e : ∀ i j,(∫ l,f i l*g j l ∂recordFrequency 1)=
      (t:ℂ)⁻¹*(∫ r in Set.Icc 0 t,F i r*G j r)) :
    (∫ l,(∑' i,f i l)*(∑' j,g j l) ∂recordFrequency 1)=
      (t:ℂ)⁻¹*(∫ r in Set.Icc 0 t,(∑' i,F i r)*(∑' j,G j r)) := by
  letI := record_probability (t := 1) one_pos
  rw [expand_pair _ ha hb (fun i => (u i).1) (fun j => (v j).1)
      (fun i => (u i).2.2.1) (fun j => (v j).2.2.1),
    expand_pair _ ha hb (fun i => (u i).2.1) (fun j => (v j).2.1)
      (fun i => (u i).2.2.2) (fun j => (v j).2.2.2),←tsum_mul_left]
  exact tsum_congr fun k => e k.1 k.2

theorem weighted_clock_pair {t : ℝ} {f g F G : ℝ → ℂ}
    (h : (∫ l,f l*g l ∂recordFrequency 1)=(t:ℂ)⁻¹*(∫ r in Set.Icc 0 t,F r*G r))
    (a b : ℂ) :
    (∫ l,(a*f l)*(b*g l) ∂recordFrequency 1)=
      (t:ℂ)⁻¹*(∫ r in Set.Icc 0 t,(a*F r)*(b*G r)) := by
  simp_rw [mul_mul_mul_comm a _ b,integral_const_mul,h]
  ring

end
end SlabHeat3D
