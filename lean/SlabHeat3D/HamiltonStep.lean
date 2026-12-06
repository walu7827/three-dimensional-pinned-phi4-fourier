import SlabHeat3D.FullBathBalance

/-! In the split approximation to the equilibrium record, the Hamiltonian
substep is volume preserving and reverses exactly. Its Gibbs weight error
is estimated on the original potential, uniformly on bounded sets. -/
namespace SlabHeat3D
open MeasureTheory Filter Set
open scoped ContDiff BigOperators NNReal ENNReal Topology
noncomputable section
variable {n M : ℕ} [NeZero M]

def slabForce (ν g ε : ℝ) (q : Field n M) (i : Site n M) : ℝ :=
  -fderiv ℝ (potential ν g ε) q (Pi.single i 1)

private theorem force_smooth (ν g ε : ℝ) : ContDiff ℝ ∞ (slabForce (n:=n) (M:=M) ν g ε) := by
  have h : ContDiff ℝ ∞ (potential (n:=n) (M:=M) ν g ε) := by unfold potential; fun_prop
  exact contDiff_pi.mpr (fun j => ((h.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const).neg)

def forceKick (ν g ε a : ℝ) (x : Phase n M) : Phase n M := (x.1,a • slabForce ν g ε x.1+x.2)
def freeStep (a : ℝ) (x : Phase n M) : Phase n M := (a • x.2+x.1,x.2)

def verletStep (ν g ε a : ℝ) (x : Phase n M) : Phase n M :=
  forceKick ν g ε (a/2) (freeStep a (forceKick ν g ε (a/2) x))

private theorem kick_volume (ν g ε a : ℝ) : MeasurePreserving (forceKick (n:=n) (M:=M) ν g ε a) volume volume := by
  letI : (volume : Measure (Field n M)).IsAddHaarMeasure := isAddHaarMeasure_volume_pi _
  exact (MeasurePreserving.id (volume : Measure (Field n M))).skew_product
    (g:=fun q p => a • slabForce ν g ε q+p)
    ((((force_smooth ν g ε).continuous.comp continuous_fst).const_smul a).add continuous_snd).measurable
    (ae_of_all _ (fun q => map_add_left_eq_self _ _))

private theorem free_volume (a : ℝ) : MeasurePreserving (freeStep (n:=n) (M:=M) a) volume volume := by
  letI : (volume : Measure (Field n M)).IsAddHaarMeasure := isAddHaarMeasure_volume_pi _
  have hs := (MeasurePreserving.id (volume : Measure (Field n M))).skew_product
    (g:=fun p (q : Field n M) => a • p+q)
    ((continuous_fst.const_smul a).add continuous_snd).measurable
    (ae_of_all _ (fun q => map_add_left_eq_self (volume : Measure (Field n M)) _))
  exact Measure.measurePreserving_swap.comp (hs.comp Measure.measurePreserving_swap)

theorem verletStep_volume (ν g ε a : ℝ) : MeasurePreserving (verletStep (n:=n) (M:=M) ν g ε a) volume volume :=
  (kick_volume ν g ε (a/2)).comp ((free_volume a).comp (kick_volume ν g ε (a/2)))

theorem verletStep_reversed (ν g ε a : ℝ) (x : Phase n M) :
    verletStep ν g ε a (momentumReverse (verletStep ν g ε a x)) = momentumReverse x := by
  have hK (u : Phase n M) : forceKick ν g ε (a/2) (momentumReverse (forceKick ν g ε (a/2) u)) = momentumReverse u := by
    simp [forceKick,momentumReverse]
  have hD (u : Phase n M) : freeStep a (momentumReverse (freeStep a u)) = momentumReverse u := by
    simp [freeStep,momentumReverse]
  unfold verletStep; rw [hK,hD,hK]

private theorem verlet_smooth (ν g ε : ℝ) : ContDiff ℝ ∞ (fun y : ℝ × Phase n M => verletStep ν g ε y.1 y.2) := by
  have hf := force_smooth (n:=n) (M:=M) ν g ε
  unfold verletStep forceKick freeStep
  fun_prop

theorem verletStep_deriv_zero (ν g ε : ℝ) (x : Phase n M) :
    HasDerivAt (fun a => verletStep ν g ε a x) (x.2,slabForce ν g ε x.1) 0 := by
  let f := slabForce (n:=n) (M:=M) ν g ε
  let P := fun a : ℝ => (a/2) • f x.1+x.2
  let Q := fun a : ℝ => a • P a+x.1
  have h0 : P 0=x.2 := by simp [P]
  have h1 : Q 0=x.1 := by simp [Q]
  have ha := (hasDerivAt_id' (0:ℝ)).div_const 2
  have hp : HasDerivAt P ((1/2:ℝ) • f x.1) 0 := (ha.smul_const _).add_const _
  have hq : HasDerivAt Q x.2 0 := by
    simpa only [id_eq,zero_smul,one_smul,h0,zero_add,add_zero] using ((hasDerivAt_id' (0:ℝ)).smul hp).add_const x.1
  have hf := ((force_smooth ν g ε).differentiable (by simp)).differentiableAt.hasFDerivAt.comp_hasDerivAt 0 hq
  have hv := (ha.smul hf).add hp
  have hv' : HasDerivAt (fun a => (a/2) • f (Q a)+P a) (f x.1) 0 := by
    convert hv using 1
    simp only [Function.comp_apply,h1,zero_div,zero_smul,zero_add,f,← add_smul]
    norm_num
  exact hq.prodMk hv'

private theorem energy_hamilton_deriv (ν g ε : ℝ) (x : Phase n M) :
    fderiv ℝ (energy ν g ε) x (x.2,slabForce ν g ε x.1) = 0 := by
  rw [fderiv_phase_sum]
  simp only [momentumD_energy,slabForce]
  have he (j) : positionD j (energy ν g ε) x = fderiv ℝ (potential ν g ε) x.1 (Pi.single j 1) :=
    position_energy_direction ν g ε x.1 x.2 _
  simp_rw [he,neg_mul,Finset.sum_neg_distrib,mul_comm]; ring

/-- Uniform quadratic energy defect of the actual Hamiltonian step, enough
for summing over a fixed time window with mesh tending to zero. -/
theorem verletStep_energy_error (ν g ε R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Phase n M, ‖x‖ ≤ R → ∀ a ∈ Icc (0:ℝ) 1,
      |energy ν g ε (verletStep ν g ε a x)-energy ν g ε x| ≤ C*a^2 := by
  let E := fun y : ℝ × Phase n M => energy ν g ε (verletStep ν g ε y.1 y.2)
  let e : ℝ × Phase n M := (1,0)
  let E₁ := fun y => fderiv ℝ E y e
  let E₂ := fun y => fderiv ℝ E₁ y e
  have hE : ContDiff ℝ ∞ E := (smooth_energy ν g ε).comp (verlet_smooth ν g ε)
  have hE₁ : ContDiff ℝ ∞ E₁ := (hE.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const
  have hE₂ : Continuous E₂ := ((hE₁.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const).continuous
  obtain ⟨B,hB⟩ := (isCompact_Icc.prod (isCompact_closedBall (0 : Phase n M) R)).exists_bound_of_continuousOn
    (s:=Icc (0:ℝ) 1 ×ˢ Metric.closedBall (0 : Phase n M) R) hE₂.continuousOn
  refine ⟨max B 0,le_max_right ..,?_⟩
  intro x hx a ha
  have hx' : x ∈ Metric.closedBall 0 R := by simpa using hx
  have hline (v : ℝ) : HasDerivAt (fun u : ℝ => (u,x)) e v := (hasDerivAt_id' v).prodMk (hasDerivAt_const v x)
  have he (v : ℝ) : HasDerivAt (fun u => E (u,x)) (E₁ (v,x)) v :=
    ((hE.differentiable (by simp)).differentiableAt.hasFDerivAt).comp_hasDerivAt v (hline v)
  have he' (v : ℝ) : HasDerivAt (fun u => E₁ (u,x)) (E₂ (v,x)) v :=
    ((hE₁.differentiable (by simp)).differentiableAt.hasFDerivAt).comp_hasDerivAt v (hline v)
  have hz : verletStep ν g ε 0 x = x := by simp [verletStep,forceKick,freeStep]
  have he0 : E₁ (0,x) = 0 := by
    have hd := ((smooth_energy ν g ε).differentiable (by simp)).differentiableAt.hasFDerivAt.comp_hasDerivAt 0
      (verletStep_deriv_zero ν g ε x)
    rw [hz,energy_hamilton_deriv] at hd
    exact (he 0).unique hd
  have hb (v : ℝ) (hv : v ∈ Icc (0:ℝ) a) : ‖E₁ (v,x)‖ ≤ max B 0 * v := by
    have H := norm_image_sub_le_of_norm_deriv_le_segment' (a:=(0:ℝ)) (b:=a)
      (fun u _ => (he' u).hasDerivWithinAt)
      (fun u hu => (hB (u,x) ⟨⟨hu.1,hu.2.le.trans ha.2⟩,hx'⟩).trans (le_max_left B 0)) v hv
    simpa only [he0,sub_zero] using H
  have H := norm_image_sub_le_of_norm_deriv_le_segment' (a:=(0:ℝ)) (b:=a)
    (fun u _ => (he u).hasDerivWithinAt)
    (fun u hu => (hb u ⟨hu.1,hu.2.le⟩).trans (mul_le_mul_of_nonneg_left hu.2.le (le_max_right B 0))) a ⟨ha.1,le_rfl⟩
  simpa only [E,hz,sub_zero,Real.norm_eq_abs,sq,mul_assoc] using H

theorem slabForce_continuous (ν g ε : ℝ) : Continuous (slabForce (n:=n) (M:=M) ν g ε) :=
  (force_smooth ν g ε).continuous

theorem verletStep_joint_continuous (ν g ε : ℝ) :
    Continuous (fun y : ℝ × Phase n M => verletStep ν g ε y.1 y.2) := (verlet_smooth ν g ε).continuous

theorem verletStep_continuous (ν g ε a : ℝ) : Continuous (verletStep (n:=n) (M:=M) ν g ε a) :=
  (verlet_smooth ν g ε).continuous.comp (continuous_const.prodMk continuous_id)

end
end SlabHeat3D
