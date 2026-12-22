import SlabHeat3D.M4Gronwall
import SlabHeat3D.M4Duhamel
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# M4: the single step of le:gr-weak

growing.tex, proof of le:gr-weak:
> `x_i=h^{-1}∫_0^hV^{(I)}(t)x_i dt-∫_0^h(1-t/h)V^{(I)}(t)𝖡^{(I)}x_i dt`.
> Replace `𝖡^{(I)}x_i` by the equation above minus the same-degree pairs
> meeting `I`, and read with `D_I`. The first term costs `Ch^{-1/2}` by
> Lemma le:gr-read(i), the `F_i` term `C√h‖F_i‖_i`, the same-degree pairs are
> integrated with (ii), and the rise with (ii) or (iv) according as `I` meets
> its three new legs or not.

`weak_step`: if `𝖡x=F+P+Q` (the forcing, the same-degree pairs, the rise),
`∫_0^h‖Re^{t𝖡}v‖²≤C₁‖v‖²` (i), `∫_0^h‖Re^{t𝖡}P‖≤κ` (ii) and
`∫_0^h|(1-t/h)⟨g,Re^{t𝖡}Q⟩|≤C₄‖g‖` (ii)/(iv), then
`‖Rx‖≤h^{-1/2}√C₁‖x‖+√h√C₁‖F‖+κ+C₄`.
-/

namespace SlabHeat3D.FiniteMin
open intervalIntegral Set

/-- **`(∫_0^hf)²≤h∫_0^hf²`.** -/
theorem sq_integral_le {f : ℝ → ℝ} (hf : Continuous f) {h : ℝ} (hh : 0<h) :
    (∫ t in (0)..h,f t)^2 ≤ h*∫ t in (0)..h,f t^2 := by
  set m := (∫ t in (0)..h,f t)/h
  have i1 : IntervalIntegrable f MeasureTheory.volume 0 h := hf.intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun t => f t^2) MeasureTheory.volume 0 h := (hf.pow 2).intervalIntegrable _ _
  have i3 : IntervalIntegrable (fun t => 2*m*f t) MeasureTheory.volume 0 h :=
    (continuous_const.mul hf).intervalIntegrable _ _
  have h0 : 0 ≤ ∫ t in (0)..h,(f t-m)^2 := integral_nonneg hh.le fun t _ => sq_nonneg _
  have e : ∫ t in (0)..h,(f t-m)^2=(∫ t in (0)..h,f t^2)-2*m*(∫ t in (0)..h,f t)+m^2*h := by
    have : ∀ t,(f t-m)^2=(f t^2-2*m*f t)+m^2 := fun t => by ring
    simp_rw [this]
    rw [integral_add (i2.sub i3) intervalIntegrable_const,integral_sub i2 i3,integral_const_mul,
      integral_const]
    simp; ring
  rw [e] at h0
  have hm : m*h=∫ t in (0)..h,f t := div_mul_cancel₀ _ hh.ne'
  nlinarith [hm]

variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
local notation "⟪" x ", " y "⟫" => @inner ℝ _ _ x y

/-- `∫_0^h‖Re^{t𝖡}v‖≤√h√C₁‖v‖` from (i). -/
theorem int_read_le (Bg : H →L[ℝ] H) (R : H →L[ℝ] G) {h C₁ : ℝ} (hh : 0<h) (hC : 0 ≤ C₁)
    (h1 : ∀ v,∫ t in (0)..h,‖R (NormedSpace.exp (t • Bg) v)‖^2 ≤ C₁*‖v‖^2) (v : H) :
    ∫ t in (0)..h,‖R (NormedSpace.exp (t • Bg) v)‖ ≤ Real.sqrt h*Real.sqrt C₁*‖v‖ := by
  have hc : Continuous fun t => ‖R (NormedSpace.exp (t • Bg) v)‖ :=
    (R.continuous.comp ((exp_cont Bg).clm_apply continuous_const)).norm
  have s := sq_integral_le hc hh
  have n0 : 0 ≤ ∫ t in (0)..h,‖R (NormedSpace.exp (t • Bg) v)‖ := integral_nonneg hh.le fun _ _ => norm_nonneg _
  have : (∫ t in (0)..h,‖R (NormedSpace.exp (t • Bg) v)‖)^2 ≤ (Real.sqrt h*Real.sqrt C₁*‖v‖)^2 := by
    rw [mul_pow,mul_pow,Real.sq_sqrt hh.le,Real.sq_sqrt hC]
    calc _ ≤ h*∫ t in (0)..h,‖R (NormedSpace.exp (t • Bg) v)‖^2 := s
      _ ≤ h*(C₁*‖v‖^2) := mul_le_mul_of_nonneg_left (h1 v) hh.le
      _ = _ := by ring
  exact (pow_le_pow_iff_left₀ n0 (by positivity) two_ne_zero).mp this

/-- **The single step of le:gr-weak.** -/
theorem weak_step (Bg : H →L[ℝ] H) (R : H →L[ℝ] G) {h C₁ κ C₄ : ℝ} (hh : 0<h) (hC : 0 ≤ C₁) (hC₄ : 0 ≤ C₄)
    (x F P Q : H) (hB : Bg x=F+P+Q)
    (h1 : ∀ v,∫ t in (0)..h,‖R (NormedSpace.exp (t • Bg) v)‖^2 ≤ C₁*‖v‖^2)
    (h2 : ∫ t in (0)..h,‖R (NormedSpace.exp (t • Bg) P)‖ ≤ κ)
    (h4 : ∀ g,∫ t in (0)..h,|(1-t/h)*⟪g, R (NormedSpace.exp (t • Bg) Q)⟫| ≤ C₄*‖g‖) :
    ‖R x‖ ≤ (Real.sqrt h)⁻¹*Real.sqrt C₁*‖x‖+Real.sqrt h*Real.sqrt C₁*‖F‖+κ+C₄ := by
  set e : H → ℝ → G := fun v t => R (NormedSpace.exp (t • Bg) v)
  have ce : ∀ v,Continuous (e v) := fun v => R.continuous.comp ((exp_cont Bg).clm_apply continuous_const)
  have cw : ∀ v,Continuous fun t => (1-t/h) • e v t := fun v =>
    ((continuous_const.sub (continuous_id.div_const h)).smul (ce v))
  have ii : ∀ v,IntervalIntegrable (e v) MeasureTheory.volume 0 h := fun v => (ce v).intervalIntegrable _ _
  have iw : ∀ v,IntervalIntegrable (fun t => (1-t/h) • e v t) MeasureTheory.volume 0 h :=
    fun v => (cw v).intervalIntegrable _ _
  have hw : ∀ t ∈ Icc 0 h,|1-t/h| ≤ 1 := by
    intro t ht
    have : t/h ≤ 1 := (div_le_one hh).mpr ht.2
    have : 0 ≤ t/h := div_nonneg ht.1 hh.le
    rw [abs_le]; constructor <;> linarith
  -- the averaging identity, read with `R`
  have hx := congrArg R (avg_identity Bg hh x)
  have eR : R x=h⁻¹ • (∫ t in (0)..h,e x t)-((∫ t in (0)..h,(1-t/h) • e F t)+
      (∫ t in (0)..h,(1-t/h) • e P t)+∫ t in (0)..h,(1-t/h) • e Q t) := by
    have iE : IntervalIntegrable (fun t => NormedSpace.exp (t • Bg) x) MeasureTheory.volume 0 h :=
      ((exp_cont Bg).clm_apply continuous_const).intervalIntegrable _ _
    have iB : IntervalIntegrable (fun t => (1-t/h) • NormedSpace.exp (t • Bg) (Bg x)) MeasureTheory.volume 0 h :=
      ((continuous_const.sub (continuous_id.div_const h)).smul
        ((exp_cont Bg).clm_apply continuous_const)).intervalIntegrable _ _
    rw [hx,map_sub,map_smul,← R.intervalIntegral_comp_comm iE,← R.intervalIntegral_comp_comm iB]
    congr 1
    rw [← integral_add (iw F) (iw P),← integral_add ((iw F).add (iw P)) (iw Q)]
    refine integral_congr fun t _ => ?_
    simp only [e,map_smul,hB,map_add,smul_add]
  -- the four terms
  have t1 : ‖h⁻¹ • ∫ t in (0)..h,e x t‖ ≤ (Real.sqrt h)⁻¹*Real.sqrt C₁*‖x‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hh)]
    calc h⁻¹*‖∫ t in (0)..h,e x t‖ ≤ h⁻¹*(Real.sqrt h*Real.sqrt C₁*‖x‖) :=
          mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm hh.le).trans
            (int_read_le Bg R hh hC h1 x)) (inv_pos.mpr hh).le
      _ = (h⁻¹*Real.sqrt h)*Real.sqrt C₁*‖x‖ := by ring
      _ = _ := by
          have hs : Real.sqrt h*Real.sqrt h=h := Real.mul_self_sqrt hh.le
          have hs0 : 0<Real.sqrt h := Real.sqrt_pos.mpr hh
          have : h⁻¹*Real.sqrt h=(Real.sqrt h)⁻¹ := by
            exact eq_inv_of_mul_eq_one_left (by rw [mul_assoc,hs,inv_mul_cancel₀ hh.ne'])
          rw [this]
  have tw : ∀ v,‖∫ t in (0)..h,(1-t/h) • e v t‖ ≤ ∫ t in (0)..h,‖e v t‖ := by
    intro v
    refine (norm_integral_le_integral_norm hh.le).trans (integral_mono_on hh.le ((cw v).norm.intervalIntegrable _ _)
      ((ce v).norm.intervalIntegrable _ _) fun t ht => ?_)
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (hw t ht)
  have t2 : ‖∫ t in (0)..h,(1-t/h) • e F t‖ ≤ Real.sqrt h*Real.sqrt C₁*‖F‖ :=
    (tw F).trans (int_read_le Bg R hh hC h1 F)
  have t3 : ‖∫ t in (0)..h,(1-t/h) • e P t‖ ≤ κ := (tw P).trans h2
  have t4 : ‖∫ t in (0)..h,(1-t/h) • e Q t‖ ≤ C₄ := by
    set Y := ∫ t in (0)..h,(1-t/h) • e Q t
    have eY : ‖Y‖^2=∫ t in (0)..h,(1-t/h)*⟪Y, e Q t⟫ := by
      rw [← real_inner_self_eq_norm_sq]
      change (innerSL ℝ Y) Y=_
      rw [← (innerSL ℝ Y).intervalIntegral_comp_comm (iw Q)]
      refine integral_congr fun t _ => ?_
      simp only [innerSL_apply_apply,real_inner_smul_right]
    have hY : ‖Y‖^2 ≤ C₄*‖Y‖ := by
      rw [eY]
      refine (le_abs_self _).trans ((abs_integral_le_integral_abs hh.le).trans (h4 Y))
    by_cases h0 : ‖Y‖=0
    · rw [h0]; exact hC₄
    · have hp : 0<‖Y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      nlinarith
  rw [eR]
  calc ‖h⁻¹ • (∫ t in (0)..h,e x t)-((∫ t in (0)..h,(1-t/h) • e F t)+(∫ t in (0)..h,(1-t/h) • e P t)+
        ∫ t in (0)..h,(1-t/h) • e Q t)‖
      ≤ ‖h⁻¹ • ∫ t in (0)..h,e x t‖+(‖∫ t in (0)..h,(1-t/h) • e F t‖+‖∫ t in (0)..h,(1-t/h) • e P t‖+
          ‖∫ t in (0)..h,(1-t/h) • e Q t‖) := by
        refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
        exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ _ := by linarith
end SlabHeat3D.FiniteMin
