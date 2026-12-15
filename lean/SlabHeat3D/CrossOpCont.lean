import SlabHeat3D.WaveMul

/-! # Norm bounds and time continuity of the cross operator

Paper (proof of Proposition pr:gap): "Integration and removal of the
Poisson width in norm give a compact operator." The time integral is taken
in operator norm, so the fixed-time operator must be bounded by the
Fourier suprema and depend continuously on time.
-/

namespace SlabHeat3D
open MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 200000
open scoped ComplexConjugate Topology
local notation "H" => Lp ℂ 2 waveLaw

theorem waveMul_norm_le {g : SlabWave → ℂ} (hg : Continuous g) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ x,‖g x‖ ≤ B) : ‖waveMul hg‖ ≤ B := by
  refine ContinuousLinearMap.opNorm_le_bound _ hB fun f => Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [waveMul_ae hg f] with x e
  rw [e,norm_mul]; exact mul_le_mul_of_nonneg_right (h x) (norm_nonneg _)

theorem waveMul_sub {g g' : SlabWave → ℂ} (hg : Continuous g) (hg' : Continuous g') :
    waveMul hg-waveMul hg'=waveMul (hg.sub hg') := by
  ext1 f
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (waveMul hg f) (waveMul hg' f),waveMul_ae hg f,waveMul_ae hg' f,
    waveMul_ae (hg.sub hg') f] with x e1 e2 e3 e4
  rw [ContinuousLinearMap.sub_apply,e1,Pi.sub_apply,e2,e3,e4,sub_mul]

theorem waveReflect_norm : ‖waveReflect‖ ≤ 1 := LinearIsometry.norm_toContinuousLinearMap_le _

theorem waveMult_norm_le {c : RelativeStep → ℂ} {S : ℝ} (hc : ∀ n,‖c n‖ ≤ S) {T : ℝ} (hT : 0 ≤ T)
    (h : ∀ n,‖c n‖ ≤ T) : ‖waveMult hc‖ ≤ T := by
  have e : waveMult hc=waveMult h := waveMult_ext h h _ (fun f n => waveMult_repr hc f n)
  rw [e]; exact (waveMult_opNorm h).trans (max_le le_rfl hT)

theorem waveMult_sub_norm {c d : RelativeStep → ℂ} {S S' : ℝ} (hc : ∀ n,‖c n‖ ≤ S) (hd : ∀ n,‖d n‖ ≤ S')
    {T : ℝ} (hT : 0 ≤ T) (h : ∀ n,‖c n-d n‖ ≤ T) : ‖waveMult hc-waveMult hd‖ ≤ T := by
  have e : waveMult hc-waveMult hd=waveMult h := waveMult_ext h h _ (fun f n => by
    rw [ContinuousLinearMap.sub_apply,map_sub,lp.coeFn_sub,Pi.sub_apply,waveMult_repr,waveMult_repr,sub_mul])
  rw [e]; exact (waveMult_opNorm h).trans (max_le le_rfl hT)

theorem waveHat_le {φ : SlabWave → ℂ} {B : ℝ} (h : ∀ x,‖φ x‖ ≤ B) (n : RelativeStep) :
    ‖waveHat φ n‖ ≤ B := by
  unfold waveHat
  refine (norm_integral_le_of_norm_le_const (C:=B) (Eventually.of_forall fun x => ?_)).trans_eq (by simp)
  have u : ‖stepWave n x‖=1 := by simp [stepWave]
  rw [norm_mul,RCLike.norm_conj,u,mul_one]; exact h x

theorem waveHat_sub_le {φ φ' : SlabWave → ℂ} (hφ : Continuous φ) (hφ' : Continuous φ') {B : ℝ}
    (h : ∀ x,‖φ x-φ' x‖ ≤ B) (n : RelativeStep) : ‖waveHat φ n-waveHat φ' n‖ ≤ B := by
  have ce : Continuous (fun w => conj (stepWave n w)) := Complex.continuous_conj.comp (stepWave_cont n)
  have e : waveHat φ n-waveHat φ' n=waveHat (fun x => φ x-φ' x) n := by
    unfold waveHat
    rw [← integral_sub (integrable_wave (f:=fun x => φ x*conj (stepWave n x)) (hφ.mul ce))
      (integrable_wave (f:=fun x => φ' x*conj (stepWave n x)) (hφ'.mul ce))]
    simp_rw [sub_mul]
  rw [e]; exact waveHat_le h n

theorem conv_repr {φ ψ : SlabWave → ℂ} (hφ : Continuous φ) (hψ : Continuous ψ) (n : RelativeStep) :
    waveBasis.repr ((memLp_wave (wconv_cont hφ hψ)).toLp _) n=waveHat φ n*waveHat ψ n := by
  rw [waveBasis_repr,← wconv_hat hφ hψ]
  unfold waveHat
  apply integral_congr_ae
  filter_upwards [(memLp_wave (wconv_cont hφ hψ)).coeFn_toLp] with x e
  rw [e]

/-- The cross operator with continuous-map arguments. -/
def crossOpC (α β φ ψ : C(SlabWave,ℂ)) : H →L[ℂ] H :=
  crossOp α.continuous β.continuous φ.continuous ψ.continuous

theorem crossOpC_eq (α β φ ψ : C(SlabWave,ℂ)) : crossOpC α β φ ψ=
    waveMul α.continuous*waveMult (repr_le_norm ((memLp_wave (wconv_cont φ.continuous ψ.continuous)).toLp _))*
      waveReflect*waveMul β.continuous := by
  simp only [crossOpC,crossOp,ContinuousLinearMap.mul_def,ContinuousLinearMap.comp_assoc]

theorem cmap_le (α : C(SlabWave,ℂ)) (x : SlabWave) : ‖α x‖ ≤ ‖α‖ := α.norm_coe_le_norm x

/-- **The cross operator is bounded by the sup norms.** -/
theorem crossOpC_norm (α β φ ψ : C(SlabWave,ℂ)) : ‖crossOpC α β φ ψ‖ ≤ ‖α‖*(‖φ‖*‖ψ‖)*‖β‖ := by
  rw [crossOpC_eq]
  refine (norm_mul_le _ _).trans (mul_le_mul ?_ (waveMul_norm_le _ (norm_nonneg _) (cmap_le β))
    (norm_nonneg _) (by positivity))
  refine (norm_mul_le _ _).trans ?_
  rw [← mul_one (‖α‖*(‖φ‖*‖ψ‖))]
  refine mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul (waveMul_norm_le _ (norm_nonneg _) (cmap_le α))
    ?_ (norm_nonneg _) (norm_nonneg _))) waveReflect_norm (norm_nonneg _) (by positivity)
  refine waveMult_norm_le _ (by positivity) fun n => ?_
  rw [conv_repr φ.continuous ψ.continuous,norm_mul]
  exact mul_le_mul (waveHat_le (cmap_le φ) n) (waveHat_le (cmap_le ψ) n) (norm_nonneg _) (norm_nonneg _)

theorem norm_mul4_le {a b c d : H →L[ℂ] H} {A B C D : ℝ} (ha : ‖a‖ ≤ A) (hb : ‖b‖ ≤ B)
    (hc : ‖c‖ ≤ C) (hd : ‖d‖ ≤ D) : ‖a*b*c*d‖ ≤ A*B*C*D := by
  have a0 := norm_nonneg a; have b0 := norm_nonneg b; have c0 := norm_nonneg c; have d0 := norm_nonneg d
  have A0 : 0 ≤ A := a0.trans ha; have B0 : 0 ≤ B := b0.trans hb; have C0 : 0 ≤ C := c0.trans hc
  calc ‖a*b*c*d‖ ≤ ‖a‖*‖b‖*‖c‖*‖d‖ := by
        refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ d0)
        refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ c0)
        exact norm_mul_le _ _
    _ ≤ A*B*C*D := by gcongr

/-- **Lipschitz dependence of the cross operator.** -/
theorem crossOpC_sub (α β φ ψ α' β' φ' ψ' : C(SlabWave,ℂ)) :
    ‖crossOpC α β φ ψ-crossOpC α' β' φ' ψ'‖ ≤ ‖α-α'‖*(‖φ‖*‖ψ‖)*‖β‖+
      ‖α'‖*(‖φ-φ'‖*‖ψ‖+‖φ'‖*‖ψ-ψ'‖)*‖β‖+‖α'‖*(‖φ'‖*‖ψ'‖)*‖β-β'‖ := by
  rw [crossOpC_eq,crossOpC_eq]
  set W := waveMult (repr_le_norm ((memLp_wave (wconv_cont φ.continuous ψ.continuous)).toLp _))
  set W' := waveMult (repr_le_norm ((memLp_wave (wconv_cont φ'.continuous ψ'.continuous)).toLp _))
  set R := waveReflect
  have e : waveMul α.continuous*W*R*waveMul β.continuous-waveMul α'.continuous*W'*R*waveMul β'.continuous=
      (waveMul α.continuous-waveMul α'.continuous)*W*R*waveMul β.continuous+
      waveMul α'.continuous*(W-W')*R*waveMul β.continuous+
      waveMul α'.continuous*W'*R*(waveMul β.continuous-waveMul β'.continuous) := by noncomm_ring
  rw [e,waveMul_sub,waveMul_sub]
  have na := waveMul_norm_le (α.continuous.sub α'.continuous) (norm_nonneg _)
    (fun x => cmap_le (α-α') x)
  have nb := waveMul_norm_le (β.continuous.sub β'.continuous) (norm_nonneg _)
    (fun x => cmap_le (β-β') x)
  have nα' := waveMul_norm_le α'.continuous (norm_nonneg _) (cmap_le α')
  have nβ := waveMul_norm_le β.continuous (norm_nonneg _) (cmap_le β)
  have nR := waveReflect_norm
  have nW : ‖W‖ ≤ ‖φ‖*‖ψ‖ := waveMult_norm_le _ (by positivity) fun n => by
    rw [conv_repr φ.continuous ψ.continuous,norm_mul]
    exact mul_le_mul (waveHat_le (cmap_le φ) n) (waveHat_le (cmap_le ψ) n) (norm_nonneg _) (norm_nonneg _)
  have nW' : ‖W'‖ ≤ ‖φ'‖*‖ψ'‖ := waveMult_norm_le _ (by positivity) fun n => by
    rw [conv_repr φ'.continuous ψ'.continuous,norm_mul]
    exact mul_le_mul (waveHat_le (cmap_le φ') n) (waveHat_le (cmap_le ψ') n) (norm_nonneg _) (norm_nonneg _)
  have nWW : ‖W-W'‖ ≤ ‖φ-φ'‖*‖ψ‖+‖φ'‖*‖ψ-ψ'‖ := waveMult_sub_norm _ _ (by positivity) fun n => by
    rw [conv_repr φ.continuous ψ.continuous,conv_repr φ'.continuous ψ'.continuous]
    have e1 : waveHat φ n*waveHat ψ n-waveHat φ' n*waveHat ψ' n=
        (waveHat φ n-waveHat φ' n)*waveHat ψ n+waveHat φ' n*(waveHat ψ n-waveHat ψ' n) := by ring
    rw [e1]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_mul]
    · exact mul_le_mul (waveHat_sub_le φ.continuous φ'.continuous (fun x => cmap_le (φ-φ') x) n)
        (waveHat_le (cmap_le ψ) n) (norm_nonneg _) (norm_nonneg _)
    · exact mul_le_mul (waveHat_le (cmap_le φ') n)
        (waveHat_sub_le ψ.continuous ψ'.continuous (fun x => cmap_le (ψ-ψ') x) n) (norm_nonneg _) (norm_nonneg _)
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · have := norm_mul4_le na nW nR nβ; simpa [mul_one] using this
  · have := norm_mul4_le nα' nWW nR nβ; simpa [mul_one] using this
  · have := norm_mul4_le nα' nW' nR nb; simpa [mul_one] using this

/-- **Time continuity of the cross operator in operator norm.** -/
theorem crossOpC_continuous {α β φ ψ : ℝ → C(SlabWave,ℂ)} (hα : Continuous α) (hβ : Continuous β)
    (hφ : Continuous φ) (hψ : Continuous ψ) :
    Continuous (fun u => crossOpC (α u) (β u) (φ u) (ψ u)) := by
  rw [continuous_iff_continuousAt]
  intro u0
  rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun u => crossOpC_sub _ _ _ _ _ _ _ _) ?_
  have c : Continuous (fun u => ‖α u-α u0‖*(‖φ u‖*‖ψ u‖)*‖β u‖+
      ‖α u0‖*(‖φ u-φ u0‖*‖ψ u‖+‖φ u0‖*‖ψ u-ψ u0‖)*‖β u‖+‖α u0‖*(‖φ u0‖*‖ψ u0‖)*‖β u-β u0‖) := by
    fun_prop
  have := c.tendsto u0
  simpa using this

end
end SlabHeat3D
