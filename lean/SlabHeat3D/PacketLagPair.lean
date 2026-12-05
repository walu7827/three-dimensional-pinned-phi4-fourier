import SlabHeat3D.PacketTimeScale
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal Matrix SchwartzMap InnerProductSpace ComplexConjugate Interval ContDiff
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000

local notation "H" => Lp ℂ 2 (cellLaw.prod waveLaw)
local notation "D" => InnerProductSpace.toDual ℂ (Lp ℂ 2 (cellLaw.prod waveLaw))

theorem response_pair_cont : Continuous (fun z : H × H => responsePair z.1 z.2) := by
  have e (y : H) : responseRiesz ((D) y)=star y := by
    change star ((D).symm ((D) y))=_
    rw [(D).symm_apply_apply]
  have c : Continuous (star : H → H) := by
    rw [←show (fun y : H => responseRiesz ((D) y))=star from funext e]
    exact responseRiesz.continuous.comp (D).continuous
  have v (f y : H) : responsePair f y=(D) (star y) f := by
    rw [←response_riesz_pair,e,star_star]
    rfl
  simp_rw [v]
  exact ((D).continuous.comp (c.comp continuous_snd)).clm_apply continuous_fst

/-- Integrability on the time square after extending h by h(0).
Only the propagated test needs an L¹ time bound. -/
theorem packet_lag_integrable {T : ℝ} {ψ : ℝ → ℂ} (cp : Continuous ψ)
    {Y h : ℝ → H} (i : IntegrableOn Y (Ioc 0 T)) (ch : ContinuousOn h (Ici 0)) :
    let m := volume.restrict (Ioc 0 T)
    Integrable (fun q : ℝ × ℝ => ψ q.1*responsePair (Y q.2) (h (max (q.1-q.2) 0))) (m.prod m) := by
  intro m
  obtain ⟨R,t⟩ := (isCompact_Icc (a:=0) (b:=T)).exists_bound_of_continuousOn cp.continuousOn
  obtain ⟨C,b⟩ := (isCompact_Icc (a:=0) (b:=T)).exists_bound_of_continuousOn
    (ch.mono Icc_subset_Ici_self)
  have cy : Integrable (fun q : ℝ × ℝ => Y q.2) (m.prod m) := Integrable.comp_snd i m
  have v : Continuous (fun q : ℝ × ℝ => h (max (q.1-q.2) 0)) :=
    ch.comp_continuous ((continuous_fst.sub continuous_snd).max continuous_const)
      (fun q => show (0:ℝ)≤max (q.1-q.2) 0 from le_max_right _ _)
  refine ((cy.norm.mul_const |C|).const_mul |R|).mono'
    ((cp.comp continuous_fst).aestronglyMeasurable.mul
      (response_pair_cont.comp_aestronglyMeasurable
        (cy.aestronglyMeasurable.prodMk v.aestronglyMeasurable))) ?_
  have a : ∀ᵐ t ∂m,t ∈ Ioc 0 T := ae_restrict_mem measurableSet_Ioc
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae a,
    Measure.quasiMeasurePreserving_snd.ae a] with q u w
  have l := b (max (q.1-q.2) 0) ⟨le_max_right _ _,
    max_le ((sub_le_self _ w.1.le).trans u.2) (u.1.le.trans u.2)⟩
  rw [norm_mul]
  exact mul_le_mul ((t _ ⟨u.1.le,u.2⟩).trans (le_abs_self _))
    ((response_pair_bound _ _).trans (mul_le_mul_of_nonneg_left
      (l.trans (le_abs_self _)) (norm_nonneg _))) (norm_nonneg _) (abs_nonneg _)

end
end SlabHeat3D
