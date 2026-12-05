import SlabHeat3D.PhysicalParityReturn
namespace SlabHeat3D
open MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal Matrix SchwartzMap InnerProductSpace ComplexConjugate Interval ContDiff
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1200000
local notation "μ" => cellLaw.prod waveLaw
local notation "H" => Lp ℂ 2 (cellLaw.prod waveLaw)
variable {ν ℓ δ B z : ℝ}

/-- Cumulative forward impacts in R12 §6, with their original signs. -/
def forwardHistory (ν ℓ : ℝ) (q : ℝ × PacketPoint) :=
  faceRead ν ℓ q.2.1 q.2.2 true (fun d => hitBy d q.1)

theorem forward_history_meas (p : 0<ν) (ℓ : ℝ) : Measurable (forwardHistory ν ℓ) :=
  face_read_measurable p ℓ measurable_snd.fst measurable_snd.snd true
    (F:=fun q d => hitBy d q.1)
    (hit_by_measurable.comp (measurable_snd.prodMk measurable_fst.fst))
    (fun _ _ => hit_by_bound _ _)

theorem forward_history_bound (p : 0<ν) (ℓ : ℝ) (q : ℝ × PacketPoint) :
    ‖forwardHistory ν ℓ q‖≤1/2 :=
  face_read_bound p _ _ _ _ (fun _ => hit_by_bound ..)

def forwardCumulative (ν ℓ : ℝ) := raySection μ (forwardHistory ν ℓ)

theorem forward_cumulative_ae (p : 0<ν) (ℓ t : ℝ) :
    ⇑(forwardCumulative ν ℓ t) =ᵐ[μ] fun x => forwardHistory ν ℓ (t,x) := by
  have u : MemLp (fun x => forwardHistory ν ℓ (t,x)) 2 μ :=
    MemLp.of_bound ((forward_history_meas p ℓ).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable (1/2)
      (ae_of_all _ fun x => forward_history_bound p ℓ (t,x))
  unfold forwardCumulative raySection
  rw [dif_pos u]
  exact u.coeFn_toLp

theorem forward_cumulative_reverse (p : 0<ν) (hl : 0<ℓ) (t : ℝ) :
    ⇑(forwardCumulative ν ℓ t) =ᵐ[μ] fun x =>
      zeroCollisionStep ν ℓ (ℓ*x.1) t (reflectNormal x.2) := by
  refine (forward_cumulative_ae p ℓ t).trans (ae_of_all _ fun x => ?_)
  change forwardHistory ν ℓ (t,x)=zeroCollisionStep ν ℓ (ℓ*x.1) t (reflectNormal x.2)
  rw [zeroCollisionStep,mul_div_cancel_left₀ _ hl.ne',face_read_reverse]
  rfl

theorem forward_cumulative_bound (p : 0<ν) (ℓ t : ℝ) :
    ‖forwardCumulative ν ℓ t‖≤1/2 := by
  have e := ray_section_square _ (forward_cumulative_ae p ℓ t)
  have b : ‖forwardCumulative ν ℓ t‖^2≤(1/2:ℝ)^2 := by
    rw [e]
    apply le_trans (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
      (integrable_const ((1/2:ℝ)^2)) (ae_of_all _ fun x =>
        pow_le_pow_left₀ (norm_nonneg _) (forward_history_bound p ℓ (t,x)) 2))
    simp
  nlinarith

theorem forward_cumulative_parity (p : 0<ν) (ℓ t : ℝ) :
    forwardCumulative ν ℓ t ∈ slabParity := by
  apply (mem_slab_parity _).mpr
  intro i
  apply Lp.ext
  have v := forward_cumulative_ae p ℓ t
  filter_upwards [axis_pull_ae i (forwardCumulative ν ℓ t),v,
    (axis_point_law i).quasiMeasurePreserving.ae v,
    Lp.coeFn_smul (axisSign i) (forwardCumulative ν ℓ t)] with x a b c d
  exact a.trans (c.trans ((axis_face_read ν ℓ i x true (fun u => hitBy u t)).trans
    ((congrArg (axisSign i * ·) b.symm).trans d.symm)))

theorem forward_cumulative_strong (p : 0<ν) (ℓ : ℝ) :
    StronglyMeasurable (forwardCumulative ν ℓ) := by
  letI : Fact ((2:ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  letI := borel H
  letI : BorelSpace H := ⟨rfl⟩
  obtain ⟨u,hu⟩ := TopologicalSpace.exists_dense_seq H
  let D := fun x : H => fun i => dist x (u i)^2
  have c : Continuous D := continuous_pi fun i => (continuous_id.dist continuous_const).pow 2
  have j : Function.Injective D := by
    intro x y h
    have e : (fun z => dist x z^2)=(fun z => dist y z^2) :=
      hu.equalizer ((continuous_const.dist continuous_id).pow 2)
        ((continuous_const.dist continuous_id).pow 2) h
    simpa using congrFun e y
  apply Measurable.stronglyMeasurable
  apply (c.measurableEmbedding j).measurable_comp_iff.mp
  apply measurable_pi_lambda
  intro i
  have m := (((forward_history_meas p ℓ).stronglyMeasurable.sub
    ((Lp.stronglyMeasurable (u i)).comp_measurable measurable_snd)).norm.pow 2)
  have e (t : ℝ) : D (forwardCumulative ν ℓ t) i=
      ∫ x,‖forwardHistory ν ℓ (t,x)-u i x‖^2 ∂μ := by
    unfold D
    rw [dist_eq_norm]
    exact ray_section_square _ ((Lp.coeFn_sub _ (u i)).trans
      ((forward_cumulative_ae p ℓ t).sub (EventuallyEq.refl _ _)))
  simp only [Function.comp_apply,e]
  exact (m.integral_prod_right' (ν:=μ)).measurable

end
end SlabHeat3D
