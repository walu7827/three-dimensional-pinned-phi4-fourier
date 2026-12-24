import Mathlib

/-! # M6, R27 §3: one-dimensional fiber tools

On one normal fiber `[c,d]` a function of the graph space is a primitive
`f X=a+∫_c^X F` with `F` integrable. We prove

* `primitive_parts`: `∫_c^d(fG+Fg)=f(d)g(d)-f(c)g(c)`, by Fubini on two triangles;
* `primitive_trace`: the one-dimensional trace estimate of R27 §3,
  `(d-c)|f(b)|^2≤∫_c^d f^2+2(d-c)∫_c^d|f||F|` at both ends `b=c,d`.
-/

namespace SlabHeat3D
open MeasureTheory Set
open scoped Interval
noncomputable section

/-- Two triangles fill the square: `∫F(X)∫_c^XG+∫G(X)∫_c^XF=(∫F)(∫G)`. -/
theorem triangle_fubini {c d : ℝ} {F G : ℝ → ℝ}
    (hF : IntegrableOn F (Ioc c d)) (hG : IntegrableOn G (Ioc c d)) :
    (∫ X in Ioc c d, F X*∫ Y in Ioc c X, G Y)+(∫ X in Ioc c d, G X*∫ Y in Ioc c X, F Y)=
      (∫ X in Ioc c d, F X)*(∫ X in Ioc c d, G X) := by
  let μ := volume.restrict (Ioc c d)
  have hFμ : Integrable F μ := hF
  have hGμ : Integrable G μ := hG
  have hprod : Integrable (fun q : ℝ × ℝ => F q.1*G q.2) (μ.prod μ) := hFμ.mul_prod hGμ
  -- inner integrals as integrals over `Ioc c d` with a cut
  have cutL : ∀ X ∈ Ioc c d, (∫ Y in Ioc c X, G Y)=∫ Y, (Iio X).indicator G Y ∂μ := by
    intro X hX
    rw [integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio]
    have : Iio X ∩ Ioc c d=Ioo c X := by
      ext Y; simp only [mem_inter_iff, mem_Iio, mem_Ioc, mem_Ioo]
      constructor
      · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨h2, h1, h2.le.trans hX.2⟩
    rw [this, integral_Ioc_eq_integral_Ioo]
  have cutR : ∀ X ∈ Ioc c d, (∫ Y in Ioc c X, F Y)=∫ Y, (Iic X).indicator F Y ∂μ := by
    intro X hX
    rw [integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
    have : Iic X ∩ Ioc c d=Ioc c X := by
      ext Y; simp only [mem_inter_iff, mem_Iic, mem_Ioc]
      constructor
      · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨h2, h1, h2.trans hX.2⟩
    rw [this]
  have e1 : (∫ X in Ioc c d, F X*∫ Y in Ioc c X, G Y)=
      ∫ X, ∫ Y, (if Y<X then F X*G Y else 0) ∂μ ∂μ := by
    refine setIntegral_congr_fun measurableSet_Ioc fun X hX => ?_
    rw [cutL X hX, ← integral_const_mul]
    congr 1; funext Y
    by_cases h : Y<X <;> simp [indicator, h]
  have e2 : (∫ X in Ioc c d, G X*∫ Y in Ioc c X, F Y)=
      ∫ X, ∫ Y, (if Y≤X then G X*F Y else 0) ∂μ ∂μ := by
    refine setIntegral_congr_fun measurableSet_Ioc fun X hX => ?_
    rw [cutR X hX, ← integral_const_mul]
    congr 1; funext Y
    by_cases h : Y≤X <;> simp [indicator, h]
  have m1 : Integrable (fun q : ℝ × ℝ => if q.2<q.1 then F q.1*G q.2 else 0) (μ.prod μ) := by
    refine hprod.mono ?_ (Filter.Eventually.of_forall fun q => ?_)
    · have hm : MeasurableSet {q : ℝ × ℝ | q.2<q.1} := measurableSet_lt measurable_snd measurable_fst
      exact (hprod.aestronglyMeasurable.indicator hm).congr
        (Filter.Eventually.of_forall fun q => by by_cases h : q.2<q.1 <;> simp [indicator, h])
    · by_cases h : q.2<q.1 <;> simp [h] <;> positivity
  have m2 : Integrable (fun q : ℝ × ℝ => if q.1≤q.2 then F q.1*G q.2 else 0) (μ.prod μ) := by
    refine hprod.mono ?_ (Filter.Eventually.of_forall fun q => ?_)
    · have hm : MeasurableSet {q : ℝ × ℝ | q.1≤q.2} := measurableSet_le measurable_fst measurable_snd
      exact (hprod.aestronglyMeasurable.indicator hm).congr
        (Filter.Eventually.of_forall fun q => by by_cases h : q.1≤q.2 <;> simp [indicator, h])
    · by_cases h : q.1≤q.2 <;> simp [h] <;> positivity
  -- swap the second triangle
  have e2' : (∫ X, ∫ Y, (if Y≤X then G X*F Y else 0) ∂μ ∂μ)=
      ∫ X, ∫ Y, (if X≤Y then F X*G Y else 0) ∂μ ∂μ := by
    rw [integral_integral_swap]
    · congr 1; funext X; congr 1; funext Y
      by_cases h : X≤Y <;> simp [h, mul_comm]
    · refine m2.swap.congr (Filter.Eventually.of_forall fun q => ?_)
      simp only [Function.uncurry]
      by_cases h : q.2≤q.1 <;> simp [h, mul_comm]
  rw [e1, e2, e2', ← integral_prod _ m1, ← integral_prod _ m2, ← integral_add m1 m2,
    ← integral_prod_mul (μ:=μ) (ν:=μ) F G]
  congr 1; funext q
  by_cases h : q.2<q.1
  · simp [h, not_le.mpr h]
  · simp [h, not_lt.mp h]

theorem primitive_continuousOn {c d : ℝ} {F : ℝ → ℝ} (hF : IntegrableOn F (Ioc c d)) :
    ContinuousOn (fun X => ∫ Y in Ioc c X, F Y) (Icc c d) := by
  rcases le_or_gt c d with hcd|hcd
  · have hI : IntegrableOn F (uIcc c d) := by
      rw [uIcc_of_le hcd, integrableOn_Icc_iff_integrableOn_Ioc]; exact hF
    have h := intervalIntegral.continuousOn_primitive_interval (μ:=volume) hI
    rw [uIcc_of_le hcd] at h
    refine h.congr fun X hX => ?_
    rw [intervalIntegral.integral_of_le hX.1]
  · rw [Icc_eq_empty (not_le.mpr hcd)]; exact continuousOn_empty _

theorem primitive_mul_integrable {c d : ℝ} {F G : ℝ → ℝ}
    (hF : IntegrableOn F (Ioc c d)) (hG : IntegrableOn G (Ioc c d)) (a : ℝ) :
    IntegrableOn (fun X => (a+∫ Y in Ioc c X, F Y)*G X) (Ioc c d) := by
  have hc : ContinuousOn (fun X => a+∫ Y in Ioc c X, F Y) (Icc c d) :=
    continuousOn_const.add (primitive_continuousOn hF)
  have hGI : IntegrableOn G (Icc c d) := (integrableOn_Icc_iff_integrableOn_Ioc (f:=G)).2 hG
  exact (hGI.continuousOn_mul hc isCompact_Icc).mono_set Ioc_subset_Icc_self

/-- **Integration by parts for primitives.** -/
theorem primitive_parts {c d : ℝ} (hcd : c≤d) {F G : ℝ → ℝ}
    (hF : IntegrableOn F (Ioc c d)) (hG : IntegrableOn G (Ioc c d)) (a b : ℝ) :
    (∫ X in Ioc c d, ((a+∫ Y in Ioc c X, F Y)*G X+F X*(b+∫ Y in Ioc c X, G Y)))=
      (a+∫ Y in Ioc c d, F Y)*(b+∫ Y in Ioc c d, G Y)-a*b := by
  have i1 := primitive_mul_integrable hF hG a
  have i2 : IntegrableOn (fun X => F X*(b+∫ Y in Ioc c X, G Y)) (Ioc c d) :=
    (primitive_mul_integrable hG hF b).congr_fun (fun X _ => mul_comm _ _) measurableSet_Ioc
  have j1 := primitive_mul_integrable hF hG 0
  have j2 := primitive_mul_integrable hG hF 0
  simp only [zero_add] at j1 j2
  have t := triangle_fubini hF hG
  rw [integral_add i1 i2]
  have s1 : (∫ X in Ioc c d, (a+∫ Y in Ioc c X, F Y)*G X)=
      a*(∫ X in Ioc c d, G X)+∫ X in Ioc c d, G X*∫ Y in Ioc c X, F Y := by
    rw [← integral_const_mul, ← integral_add (hG.const_mul a) (j1.congr_fun
      (fun X _ => mul_comm _ _) measurableSet_Ioc)]
    congr 1; funext X; ring
  have s2 : (∫ X in Ioc c d, F X*(b+∫ Y in Ioc c X, G Y))=
      b*(∫ X in Ioc c d, F X)+∫ X in Ioc c d, F X*∫ Y in Ioc c X, G Y := by
    rw [← integral_const_mul, ← integral_add (hF.const_mul b) (j2.congr_fun
      (fun X _ => mul_comm _ _) measurableSet_Ioc)]
    congr 1; funext X; ring
  rw [s1, s2]; linarith [t]

/-- **R27 §3, the one-dimensional trace estimate**, at the right end. -/
theorem primitive_trace_right {c d : ℝ} (hcd : c<d) {F : ℝ → ℝ}
    (hF : IntegrableOn F (Ioc c d)) (a : ℝ) :
    (d-c)*(a+∫ Y in Ioc c d, F Y)^2≤
      (∫ X in Ioc c d, (a+∫ Y in Ioc c X, F Y)^2)+
        2*(d-c)*∫ X in Ioc c d, |a+∫ Y in Ioc c X, F Y| * |F X| := by
  let f := fun X => a+∫ Y in Ioc c X, F Y
  have hfc : ContinuousOn f (Icc c d) := continuousOn_const.add (primitive_continuousOn hF)
  have hfF : IntegrableOn (fun X => f X*F X) (Ioc c d) :=
    (primitive_mul_integrable hF hF a)
  have hfF' : IntegrableOn (fun X => |f X| * |F X|) (Ioc c d) := by
    exact IntegrableOn.congr_fun (Integrable.abs hfF) (fun X _ => abs_mul _ _) measurableSet_Ioc
  have hf2 : IntegrableOn (fun X => f X^2) (Ioc c d) := by
    have := (hfc.pow 2).integrableOn_compact (μ:=volume) isCompact_Icc
    exact this.mono_set Ioc_subset_Icc_self
  set K := ∫ X in Ioc c d, |f X| * |F X|
  -- pointwise: `f(d)^2≤f(X)^2+2K` for `X∈[c,d]`
  have pt : ∀ X ∈ Ioc c d, f d^2≤f X^2+2*K := by
    intro X hX
    have hsplit : ∀ Z ∈ Icc X d, f Z=f X+∫ Y in Ioc X Z, F Y := by
      intro Z hZ
      simp only [f]
      rw [add_assoc]; congr 1
      rw [← setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hF.mono_set (Ioc_subset_Ioc le_rfl hX.2)) (hF.mono_set (Ioc_subset_Ioc hX.1.le hZ.2)),
        Ioc_union_Ioc_eq_Ioc hX.1.le hZ.1]
    have hFX : IntegrableOn F (Ioc X d) := hF.mono_set (Ioc_subset_Ioc hX.1.le le_rfl)
    have pp := primitive_parts hX.2 hFX hFX (f X) (f X)
    have e : (∫ Z in Ioc X d, ((f X+∫ Y in Ioc X Z, F Y)*F Z+F Z*(f X+∫ Y in Ioc X Z, F Y)))=
        ∫ Z in Ioc X d, 2*(f Z*F Z) := by
      refine setIntegral_congr_fun measurableSet_Ioc fun Z hZ => ?_
      rw [← hsplit Z ⟨hZ.1.le, hZ.2⟩]; ring
    rw [e, ← hsplit d ⟨hX.2, le_rfl⟩, integral_const_mul] at pp
    have b1 : (∫ Z in Ioc X d, f Z*F Z)≤∫ Z in Ioc X d, |f Z| * |F Z| := by
      refine setIntegral_mono_on (hfF.mono_set (Ioc_subset_Ioc hX.1.le le_rfl))
        (hfF'.mono_set (Ioc_subset_Ioc hX.1.le le_rfl)) measurableSet_Ioc fun Z _ => ?_
      rw [← abs_mul]; exact le_abs_self _
    have b2 : (∫ Z in Ioc X d, |f Z| * |F Z|)≤K :=
      setIntegral_mono_set hfF' (Filter.Eventually.of_forall fun Z => by positivity)
        (Filter.Eventually.of_forall (Ioc_subset_Ioc hX.1.le le_rfl))
    nlinarith
  have hint := setIntegral_mono_on (integrableOn_const (by simp))
    (hf2.add (integrableOn_const (by simp))) measurableSet_Ioc pt
  have ea : (∫ x in Ioc c d, (((fun X => f X^2)+fun _ => 2*K : ℝ → ℝ)) x)=
      (∫ x in Ioc c d, f x^2)+∫ _ in Ioc c d, 2*K := integral_add hf2 (integrableOn_const (by simp))
  rw [ea, setIntegral_const, setIntegral_const] at hint
  simp only [Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hcd.le),
    smul_eq_mul] at hint
  change (d-c)*f d^2≤_
  linarith

/-- **R27 §3, the one-dimensional trace estimate**, at the left end. -/
theorem primitive_trace_left {c d : ℝ} (hcd : c<d) {F : ℝ → ℝ}
    (hF : IntegrableOn F (Ioc c d)) (a : ℝ) :
    (d-c)*a^2≤
      (∫ X in Ioc c d, (a+∫ Y in Ioc c X, F Y)^2)+
        2*(d-c)*∫ X in Ioc c d, |a+∫ Y in Ioc c X, F Y| * |F X| := by
  let f := fun X => a+∫ Y in Ioc c X, F Y
  have hfc : ContinuousOn f (Icc c d) := continuousOn_const.add (primitive_continuousOn hF)
  have hfF : IntegrableOn (fun X => f X*F X) (Ioc c d) := primitive_mul_integrable hF hF a
  have hfF' : IntegrableOn (fun X => |f X| * |F X|) (Ioc c d) := by
    exact IntegrableOn.congr_fun (Integrable.abs hfF) (fun X _ => abs_mul _ _) measurableSet_Ioc
  have hf2 : IntegrableOn (fun X => f X^2) (Ioc c d) := by
    have := (hfc.pow 2).integrableOn_compact (μ:=volume) isCompact_Icc
    exact this.mono_set Ioc_subset_Icc_self
  set K := ∫ X in Ioc c d, |f X| * |F X|
  have pt : ∀ X ∈ Ioc c d, a^2≤f X^2+2*K := by
    intro X hX
    have hFX : IntegrableOn F (Ioc c X) := hF.mono_set (Ioc_subset_Ioc le_rfl hX.2)
    have pp := primitive_parts hX.1.le hFX hFX a a
    have e : (∫ Z in Ioc c X, ((a+∫ Y in Ioc c Z, F Y)*F Z+F Z*(a+∫ Y in Ioc c Z, F Y)))=
        ∫ Z in Ioc c X, 2*(f Z*F Z) :=
      setIntegral_congr_fun measurableSet_Ioc fun Z _ => by simp only [f]; ring
    rw [e, integral_const_mul] at pp
    have b1 : -(∫ Z in Ioc c X, f Z*F Z)≤∫ Z in Ioc c X, |f Z| * |F Z| := by
      rw [← integral_neg]
      refine setIntegral_mono_on (hfF.mono_set (Ioc_subset_Ioc le_rfl hX.2)).neg
        (hfF'.mono_set (Ioc_subset_Ioc le_rfl hX.2)) measurableSet_Ioc fun Z _ => ?_
      rw [← abs_mul]; exact neg_le_abs _
    have b2 : (∫ Z in Ioc c X, |f Z| * |F Z|)≤K :=
      setIntegral_mono_set hfF' (Filter.Eventually.of_forall fun Z => by positivity)
        (Filter.Eventually.of_forall (Ioc_subset_Ioc le_rfl hX.2))
    change a^2≤(a+∫ Y in Ioc c X, F Y)^2+2*K
    nlinarith
  have hint := setIntegral_mono_on (integrableOn_const (by simp))
    (hf2.add (integrableOn_const (by simp))) measurableSet_Ioc pt
  have ea : (∫ x in Ioc c d, (((fun X => f X^2)+fun _ => 2*K : ℝ → ℝ)) x)=
      (∫ x in Ioc c d, f x^2)+∫ _ in Ioc c d, 2*K := integral_add hf2 (integrableOn_const (by simp))
  rw [ea, setIntegral_const, setIntegral_const] at hint
  simp only [Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hcd.le),
    smul_eq_mul] at hint
  linarith

end
end SlabHeat3D
