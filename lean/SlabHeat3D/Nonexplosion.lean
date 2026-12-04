import SlabHeat3D.ExitTime
import SlabHeat3D.PotentialWork
import SlabHeat3D.PreparedMoment

/-! A pathwise finite-horizon bound independent of the cutoff radius. Subtract
only the momentum forcing; the shifted phase has an ordinary time derivative. -/
namespace SlabHeat3D
open Set Metric
open scoped ContDiff NNReal
noncomputable section
variable {n M : ℕ} [NeZero M]

theorem phase_norm_of_energy_le {ν g ε A : ℝ} (hν : 0 < ν) (hg : 0 ≤ g) (hε : 0 ≤ ε)
    {x : Phase n M} (hA : energy ν g ε x ≤ A) :
    ‖x‖ ≤ max (Real.sqrt (2*A)/ν) (Real.sqrt (2*A)) := by
  have h := (energy_coercive ν hg hε x).trans hA
  have hk : 0 ≤ ∑ i, x.2 i ^ 2/2 := by positivity
  have hq : 0 ≤ ∑ i, ν^2*x.1 i ^ 2/2 := by positivity
  rw [Prod.norm_def]
  apply max_le_max
  · apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    apply (le_div_iff₀ hν).mpr
    apply Real.le_sqrt_of_sq_le
    have hp : ν^2 * x.1 i ^ 2/2 ≤ ∑ j, ν^2*x.1 j ^ 2/2 :=
      Finset.single_le_sum (fun (j : Site n M) _ => (show 0 ≤ ν^2*x.1 j^2/2 by positivity)) (Finset.mem_univ i)
    rw [Real.norm_eq_abs,mul_pow,sq_abs]
    nlinarith only [hp,h,hk]
  · apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
    intro i
    apply Real.le_sqrt_of_sq_le
    have hp : x.2 i ^ 2/2 ≤ ∑ j, x.2 j ^ 2/2 :=
      Finset.single_le_sum (fun (j : Site n M) _ => (show 0 ≤ x.2 j^2/2 by positivity)) (Finset.mem_univ i)
    rw [Real.norm_eq_abs,sq_abs]
    linarith

private theorem energy_nonneg (ν : ℝ) {g ε : ℝ} (hg : 0 ≤ g) (hε : 0 ≤ ε)
    (x : Phase n M) : 0 ≤ energy ν g ε x :=
  (show 0 ≤ (∑ s, x.2 s^2/2) + ∑ s, ν^2*x.1 s^2/2 by positivity).trans (energy_coercive ν hg hε x)

/-- The same bound works for every cutoff, with the path and finite horizon
fixed. It may depend on the slab, parameters, forcing and initial state. -/
theorem cutoff_uniform_bound {ν g ε T : ℝ} (hν : 0 < ν) (hg : 0 ≤ g) (hε : 0 ≤ ε)
    (hT : 0 ≤ T) (W : ℝ → Field n M) (hW : Continuous W) (x₀ : Phase n M) :
    ∃ R : ℝ, ∀ (c : ContDiffBump (0 : Phase n M)) (X : ℝ → Phase n M),
      IsRecord (cutSlabDrift c ν g ε) (fun t => (0,W t)) x₀ T X →
      ∀ t ∈ Icc 0 T, ‖X t‖ ≤ R := by
  let Z := fun t => W t - W 0
  let P := fun t => ((0,Z t) : Phase n M)
  have hZ : Continuous Z := hW.sub continuous_const
  have hP : Continuous P := continuous_const.prodMk hZ
  obtain ⟨B,hB⟩ := (isCompact_Icc (a:=0) (b:=T)).exists_bound_of_continuousOn hP.continuousOn
  have hCost : Continuous (driveEnergyCost (n:=n) (M:=M) ν g ε) := by
    unfold driveEnergyCost potential
    fun_prop
  obtain ⟨C,hC⟩ := (isCompact_Icc (a:=0) (b:=T)).exists_bound_of_continuousOn
    (hCost.comp hZ).continuousOn
  let G := gronwallBound (energy ν g ε x₀) 4 (max C 0) T
  refine ⟨max (Real.sqrt (2*G)/ν) (Real.sqrt (2*G))+B,?_⟩
  intro c X hX
  let Y := fun t => X t - P t
  have hcY : ContinuousOn Y (Icc 0 T) := hX.1.sub hP.continuousOn
  have hE := smooth_energy (n:=n) (M:=M) ν g ε
  let F := fun t => energy ν g ε (Y t)
  let F' := fun t => fderiv ℝ (energy ν g ε) (Y t) (cutSlabDrift c ν g ε (X t))
  have hdiff (t) (ht : t ∈ Ico 0 T) : HasDerivWithinAt F (F' t) (Ici t) t := by
    have hd := hX.deriv_sub_drive (cutSlabDrift_smooth c ν g ε).continuous ht
    have hy : HasDerivWithinAt Y (cutSlabDrift c ν g ε (X t)) (Ici t) t := by
      simpa only [Y,P,Z,Prod.mk_sub_mk,sub_self] using hd
    exact ((hE.differentiable (by simp)) (Y t)).hasFDerivAt.comp_hasDerivWithinAt t hy
  have h0 : F 0 = energy ν g ε x₀ := by
    simp [F,Y,P,Z,hX.2 0 ⟨le_rfl,hT⟩,show ((0,0):Phase n M) = 0 from rfl]
  have hbd (t) (ht : t ∈ Ico 0 T) : F' t ≤ 4*F t + max C 0 := by
    have hxy : X t = ((Y t).1,(Y t).2 + Z t) := by
      ext s <;> simp [Y,P]
    have h := shifted_energy_drift_le ν hg hε (Y t).1 (Y t).2 (Z t)
    rw [← hxy,Prod.mk.eta] at h
    have hct : driveEnergyCost ν g ε (Z t) ≤ max C 0 :=
      (le_abs_self _).trans ((hC t ⟨ht.1,ht.2.le⟩).trans (le_max_left ..))
    have hR : 0 ≤ 4*F t + max C 0 := by
      have hn : 0 ≤ F t := energy_nonneg ν hg hε (Y t)
      positivity
    change fderiv ℝ (energy ν g ε) (Y t) (c (X t) • slabDrift ν g ε (X t)) ≤ _
    rw [map_smul,smul_eq_mul]
    calc
      _ ≤ c (X t) * (4*F t + max C 0) :=
        mul_le_mul_of_nonneg_left (h.trans (add_le_add le_rfl hct)) c.nonneg
      _ ≤ _ := mul_le_of_le_one_left hR c.le_one
  intro t ht
  have h := le_gronwallBound_of_liminf_deriv_right_le
    (hE.continuous.comp_continuousOn hcY) (fun u hu _ hr => (hdiff u hu).liminf_right_slope_le hr)
    h0.le hbd t ht
  rw [sub_zero] at h
  have hgT : energy ν g ε (Y t) ≤ G :=
    h.trans (gronwallBound_mono (energy_nonneg ν hg hε x₀) (le_max_right ..) (by norm_num) ht.2)
  calc
    ‖X t‖ = ‖Y t + P t‖ := by simp [Y]
    _ ≤ ‖Y t‖ + ‖P t‖ := norm_add_le ..
    _ ≤ _ := add_le_add (phase_norm_of_energy_le hν hg hε hgT) (hB t ht)

end
end SlabHeat3D
