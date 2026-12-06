import SlabHeat3D.GlobalTrajectory
namespace SlabHeat3D
open Set Metric MeasureTheory Filter
open scoped NNReal Topology ContDiff
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]

/-- A linear variational equation on a whole finite horizon with a continuous
additive input. The exponential bound uses only the linearized drift on this path. -/
theorem linear_record_variation {T : ℝ} (hT : 0≤T) (A : ℝ → E →L[ℝ] E) (hA : Continuous A)
    (w : ℝ → E) (hw : Continuous w) {K B : ℝ} (hK : 0<K) (hB : 0≤B)
    (hAK : ∀ t ∈ Icc 0 T, ‖A t‖ ≤ K) (hwB : ∀ t ∈ Icc 0 T, ‖w t‖ ≤ B) :
    ∃ Y : ℝ → E, ContinuousOn Y (Icc 0 T) ∧
      (∀ t ∈ Icc 0 T, Y t = w t + ∫ s in (0:ℝ)..t, A s (Y s)) ∧
      ∀ t ∈ Icc 0 T, ‖Y t‖ ≤ B*Real.exp (K*t) := by
  let G := gronwallBound 0 K (K*B) T
  have hG : 0≤G := by
    change 0 ≤ gronwallBound 0 K (K*B) T
    rw [gronwallBound_of_K_ne_0 hK.ne']; simp only [zero_mul,zero_add]
    exact mul_nonneg (div_nonneg (mul_nonneg hK.le hB) hK.le) (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hK.le hT)))
  let c : ContDiffBump (0:E) := {rIn:=G+1, rOut:=G+2, rIn_pos:=by linarith, rIn_lt_rOut:=by linarith}
  let cut := fun y : E => c y • y
  have hcut : ContDiff ℝ ∞ cut := c.contDiff.smul contDiff_id
  have hcs : HasCompactSupport cut := c.hasCompactSupport.smul_right
  obtain ⟨D,hD⟩ := hcut.continuous.bounded_above_of_compact_support hcs
  obtain ⟨J,hJ⟩ := (hcut.fderiv_right (m:=∞) (by simp)).continuous.bounded_above_of_compact_support (hcs.fderiv (𝕜:=ℝ))
  have hLip : LipschitzWith J.toNNReal cut := lipschitzWith_of_nnnorm_fderiv_le (hcut.differentiable (by simp))
    (fun y => show ‖fderiv ℝ cut y‖ ≤ (J.toNNReal:ℝ) from (hJ y).trans (Real.le_coe_toNNReal J))
  let F := fun t (y : E) => A t (cut y + w t)
  let L := (K*(D+B)).toNNReal
  let t₀ : Icc (0:ℝ) T := ⟨0,le_rfl,hT⟩
  have hpic : IsPicardLindelof F t₀ (0:E) (L*T.toNNReal) 0 L (K.toNNReal*J.toNNReal) := by
    constructor
    · intro t ht
      apply lipschitzOnWith_iff_dist_le_mul.mpr; intro y _ y' _
      rw [dist_eq_norm (F t y)]
      change ‖A t (cut y + w t) - A t (cut y' + w t)‖ ≤ _
      rw [←map_sub,add_sub_add_right_eq_sub]
      have hh := hLip.dist_le_mul y y'
      rw [dist_eq_norm] at hh
      calc
        _ ≤ ‖A t‖ * ‖cut y-cut y'‖ := (A t).le_opNorm _
        _ ≤ K*((J.toNNReal:ℝ)*dist y y') := mul_le_mul (hAK t ht) hh (norm_nonneg _) hK.le
        _ = _ := by simp [Real.toNNReal_of_nonneg hK.le,mul_assoc]
    · intro y _; exact (hA.clm_apply (continuous_const.add hw)).continuousOn
    · intro t ht y _
      exact ((A t).le_opNorm _).trans ((mul_le_mul (hAK t ht) ((norm_add_le ..).trans (add_le_add (hD y) (hwB t ht))) (norm_nonneg _) hK.le).trans (Real.le_coe_toNNReal _))
    · simp [t₀,hT]
  obtain ⟨y,hy₀,hy⟩ := hpic.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have hyC : ContinuousOn y (Icc 0 T) := fun t ht => (hy t ht).continuousWithinAt
  have hy0 : y 0=0 := hy₀
  have bd (t) (ht : t ∈ Ico 0 T) : ‖F t (y t)‖ ≤ K*‖y t‖ + K*B := by
    have h := show t ∈ Icc 0 T from ⟨ht.1,ht.2.le⟩
    have hcut' : ‖cut (y t)‖ ≤ ‖y t‖ := by
      rw [show cut (y t)=c (y t) • y t from rfl,norm_smul,Real.norm_of_nonneg c.nonneg]
      exact mul_le_of_le_one_left (norm_nonneg _) c.le_one
    rw [←mul_add]
    exact ((A t).le_opNorm _).trans (mul_le_mul (hAK t h) ((norm_add_le ..).trans (add_le_add hcut' (hwB t h))) (norm_nonneg _) hK.le)
  have hgr (t) (ht : t ∈ Icc 0 T) : ‖y t‖ ≤ gronwallBound 0 K (K*B) t := by
    simpa only [sub_zero] using norm_le_gronwallBound_of_norm_deriv_right_le hyC
      (fun s hs => (hy s ⟨hs.1,hs.2.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs))
      (by rw [hy0,norm_zero]) bd t ht
  have hcEq (t) (ht : t ∈ Icc 0 T) : cut (y t)=y t := by
    have hh := (hgr t ht).trans (gronwallBound_mono (le_refl 0) (mul_nonneg hK.le hB) hK.le ht.2)
    have hm : y t ∈ closedBall (0:E) c.rIn := by rw [mem_closedBall,dist_zero_right]; change ‖y t‖ ≤ G+1; linarith
    simp [cut,c.one_of_mem_closedBall hm]
  refine ⟨fun t => w t + y t,hw.continuousOn.add hyC,?_,?_⟩
  · intro t ht
    have hs : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
    have he : (∫ s in (0:ℝ)..t, A s (w s+y s)) = y t-y 0 := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 (hyC.mono hs)
      · intro s h
        have hu := hs (mem_Icc_of_Ioo h)
        simpa only [F,hcEq s hu,add_comm] using (hy s hu).hasDerivAt (Icc_mem_nhds h.1 (h.2.trans_le ht.2))
      · exact (hA.continuousOn.clm_apply ((hw.continuousOn.add hyC).mono hs)).intervalIntegrable_of_Icc ht.1
    rw [he,hy0,sub_zero]
  · intro t ht
    have hh := hgr t ht
    rw [gronwallBound_of_K_ne_0 hK.ne'] at hh
    simp only [zero_mul,zero_add,mul_div_cancel_left₀ B hK.ne'] at hh
    exact (norm_add_le ..).trans ((add_le_add (hwB t ht) hh).trans_eq (by ring))
end
end SlabHeat3D
