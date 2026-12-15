import SlabHeat3D.NullAxes

/-! # M3, pr:gap null space: smooth cutoffs on the wave torus

Paper (proof of Proposition pr:gap): "Multiply the identity by a smooth
nonnegative cutoff there." A product of smooth transitions of the cosine of
each angle difference is supported in the δ-ball, takes values in `[0,1]`,
is positive at the centre and is smooth in every angular chart.
-/

namespace SlabHeat3D
open MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 200000
open scoped Topology Real ContDiff

theorem circle_cos_norm (θ : WaveCircle) : (fourier 1 θ).re=Real.cos ‖θ‖ := by
  induction θ using QuotientAddGroup.induction_on with
  | H x =>
    rw [fourier_coe_apply,AddCircle.norm_eq,Real.cos_abs]
    have e : 2*(π:ℂ)*Complex.I*((1:ℤ):ℂ)*(x:ℂ)/((2*π:ℝ):ℂ)=(x:ℂ)*Complex.I := by
      push_cast
      field_simp
    rw [e,Complex.exp_ofReal_mul_I_re]
    have : x-round ((2*π)⁻¹*x)*(2*π)=x-(round ((2*π)⁻¹*x):ℤ)*(2*π) := rfl
    rw [this,Real.cos_sub_int_mul_two_pi]

theorem circle_lift_smooth (a : WaveCircle) :
    ContDiff ℝ ∞ (fun t : ℝ => (fourier 1 (a+(t:WaveCircle))).re) := by
  have e (t : ℝ) : (fourier 1 (a+(t:WaveCircle))).re=
      (fourier 1 a).re*Real.cos t-(fourier 1 a).im*Real.sin t := by
    rw [show fourier 1 (a+(t:WaveCircle))=fourier 1 a*fourier 1 (t:WaveCircle) by
      simp only [fourier_apply,smul_add,AddCircle.toCircle_add,Circle.coe_mul],fourier_coe_apply]
    have e : 2*(π:ℂ)*Complex.I*((1:ℤ):ℂ)*(t:ℂ)/((2*π:ℝ):ℂ)=(t:ℂ)*Complex.I := by
      push_cast
      field_simp
    rw [e,Complex.mul_re,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im]
  simp_rw [e]
  fun_prop

/-- One circle factor of the cutoff. -/
def circBump (δ : ℝ) (θ : WaveCircle) : ℝ := Real.smoothTransition ((fourier 1 θ).re-Real.cos δ)

theorem circBump_mem (δ : ℝ) (θ : WaveCircle) : circBump δ θ ∈ Icc (0:ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

theorem circBump_cont (δ : ℝ) : Continuous (circBump δ) := by
  unfold circBump
  exact Real.smoothTransition.continuous.comp
    ((Complex.continuous_re.comp (fourier 1).continuous).sub continuous_const)

theorem circBump_zero {δ : ℝ} (h0 : 0<δ) (hδ : δ ≤ π) : 0<circBump δ 0 := by
  apply Real.smoothTransition.pos_of_pos
  rw [circle_cos_norm,norm_zero]
  have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hδ h0
  linarith

theorem circBump_support {δ : ℝ} (h0 : 0 ≤ δ) (hδ : δ ≤ π) {θ : WaveCircle} (h : circBump δ θ≠0) : ‖θ‖<δ := by
  by_contra n
  push_neg at n
  apply h
  apply Real.smoothTransition.zero_of_nonpos
  rw [circle_cos_norm]
  have h1 := AddCircle.norm_le_half_period (2*π) (by positivity : (2*π) ≠ 0) (x:=θ)
  have h2 : |2*π|/2=π := by rw [abs_of_pos (by positivity)]; ring
  have := Real.cos_le_cos_of_nonneg_of_le_pi h0 (by linarith) n
  linarith

theorem circBump_lift (δ : ℝ) (a : WaveCircle) :
    ContDiff ℝ ∞ (fun t : ℝ => circBump δ (a+(t:WaveCircle))) :=
  Real.smoothTransition.contDiff.comp ((circle_lift_smooth a).sub contDiff_const)

def slabBump (δ : ℝ) (a : SlabWave) : ℝ := circBump δ a.1*circBump δ a.2.1*circBump δ a.2.2

/-- **The cutoff centred at `b`.** -/
def cutoff (b : FreeWaves) (δ : ℝ) (w : FreeWaves) : ℝ :=
  slabBump δ (w.1-b.1)*slabBump δ (w.2.1-b.2.1)*slabBump δ (w.2.2-b.2.2)

private theorem mul_mem01 {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    x*y ∈ Icc (0:ℝ) 1 :=
  ⟨mul_nonneg hx.1 hy.1,mul_le_one₀ hx.2 hy.1 hy.2⟩

theorem slabBump_mem (δ : ℝ) (a : SlabWave) : slabBump δ a ∈ Icc (0:ℝ) 1 :=
  mul_mem01 (mul_mem01 (circBump_mem _ _) (circBump_mem _ _)) (circBump_mem _ _)

theorem cutoff_mem (b : FreeWaves) (δ : ℝ) (w : FreeWaves) : cutoff b δ w ∈ Icc (0:ℝ) 1 :=
  mul_mem01 (mul_mem01 (slabBump_mem _ _) (slabBump_mem _ _)) (slabBump_mem _ _)

theorem slabBump_cont (δ : ℝ) : Continuous (slabBump δ) := by
  unfold slabBump
  have := circBump_cont δ
  fun_prop

theorem cutoff_cont (b : FreeWaves) (δ : ℝ) : Continuous (cutoff b δ) := by
  unfold cutoff
  have := slabBump_cont δ
  fun_prop

theorem cutoff_center (b : FreeWaves) {δ : ℝ} (h0 : 0<δ) (hδ : δ ≤ π) : 0<cutoff b δ b := by
  have c := circBump_zero h0 hδ
  simp only [cutoff,slabBump,sub_self,Prod.fst_zero,Prod.snd_zero]
  positivity

theorem slabBump_support {δ : ℝ} (h0 : 0 ≤ δ) (hδ : δ ≤ π) {a : SlabWave} (h : slabBump δ a≠0) :
    ‖a‖<δ := by
  unfold slabBump at h
  simp only [mul_ne_zero_iff] at h
  simp only [Prod.norm_def,max_lt_iff]
  exact ⟨circBump_support h0 hδ h.1.1,circBump_support h0 hδ h.1.2,circBump_support h0 hδ h.2⟩

theorem cutoff_support (b : FreeWaves) {δ : ℝ} (h0 : 0 ≤ δ) (hδ : δ ≤ π) {w : FreeWaves}
    (h : cutoff b δ w≠0) : dist w b<δ := by
  unfold cutoff at h
  simp only [mul_ne_zero_iff] at h
  rw [dist_eq_norm]
  simp only [Prod.norm_def,max_lt_iff,Prod.fst_sub,Prod.snd_sub]
  have a := slabBump_support h0 hδ h.1.1
  have c := slabBump_support h0 hδ h.1.2
  have d := slabBump_support h0 hδ h.2
  simp only [Prod.norm_def,max_lt_iff,Prod.fst_sub,Prod.snd_sub] at a c d
  exact ⟨a,c,d⟩

theorem slabBump_lift (δ : ℝ) (a : SlabWave) :
    ContDiff ℝ ∞ (fun t : RealTriple => slabBump δ (a+torusAngles t)) := by
  have e (x : WaveCircle) := circBump_lift δ x
  have : (fun t : RealTriple => slabBump δ (a+torusAngles t))=fun t =>
      circBump δ (a.1+(t.1:WaveCircle))*circBump δ (a.2.1+(t.2.1:WaveCircle))*
        circBump δ (a.2.2+(t.2.2:WaveCircle)) := rfl
  rw [this]
  exact (((e _).comp contDiff_fst).mul ((e _).comp (contDiff_fst.comp contDiff_snd))).mul
    ((e _).comp (contDiff_snd.comp contDiff_snd))

/-- **The cutoff is smooth in every angular chart.** -/
theorem cutoff_lift (b k : FreeWaves) (δ : ℝ) :
    ContDiff ℝ ∞ (fun u : WaveOffsets => cutoff b δ (shiftWaves k u)) := by
  have e (a : SlabWave) := slabBump_lift δ a
  have : (fun u : WaveOffsets => cutoff b δ (shiftWaves k u))=fun u =>
      slabBump δ ((k.1-b.1)+torusAngles u.1)*slabBump δ ((k.2.1-b.2.1)+torusAngles u.2.1)*
        slabBump δ ((k.2.2-b.2.2)+torusAngles u.2.2) := by
    funext u
    simp only [cutoff,shiftWaves]
    congr 3 <;> abel
  rw [this]
  exact (((e _).comp contDiff_fst).mul ((e _).comp (contDiff_fst.comp contDiff_snd))).mul
    ((e _).comp (contDiff_snd.comp contDiff_snd))

end
end SlabHeat3D
