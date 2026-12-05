import SlabHeat3D.FirstCollisionLocalForm
import SlabHeat3D.ReferenceApproximation
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000


local notation "oneSpring" => (by norm_num : (0:ℝ)≤1)

/-- R5 (42) at t=q/ε². The zero branch only totalizes the finitely
many sizes where the Hartree construction may not yet apply. -/
def clockContraction (n M : ℕ) [NeZero M] {ν ε : ℝ} (p : 0<ν) (he : 0≤ε)
    (q l u : ℝ) : ℂ :=
  if hs : 3*ε<ν^4 then
    signedContraction (periodicTwoTime ν u)
      (nativeFace (hartreeEnergyRoot n M p oneSpring he hs) (l*ε^2/q))
  else 0

theorem clock_contraction_measurable (n M : ℕ) [NeZero M] {ν ε : ℝ}
    (p : 0<ν) (he : 0≤ε) :
    Measurable (fun z : (ℝ × ℝ) × ℝ => clockContraction n M p he z.1.1 z.1.2 z.2) := by
  unfold clockContraction
  by_cases hs : 3*ε<ν^4
  · simp only [dif_pos hs]
    apply contraction_measurable
    · intro i j
      exact (short_cov_continuous (barePeriodic ν n M) 0 i j).measurable.comp measurable_snd
    · intro i j
      exact (native_face_measurable p he hs i j).comp
        ((measurable_fst.snd.mul measurable_const).div measurable_fst.fst)
  · simp only [dif_neg hs]
    exact measurable_const

/-- The R5 bracket estimate with the uniform operator bounds, prior
to any removal of the short time cutoff. -/
theorem clock_contraction_bound {ν : ℝ} (p : 0<ν) :
    ∃ B : ℝ,0≤B ∧ ∀ (n M : ℕ) [NeZero M] {ε : ℝ} (he : 0≤ε)
      (q l u : ℝ),0≤u → ‖clockContraction n M p he q l u‖≤B := by
  let F := forwardCost ν 1
  let c := (1+1/ν^2)*F*(1+1/ν^2)
  let f := F*(1/2)*F
  have a : 0≤F := zero_le_one.trans (forward_cost_one oneSpring)
  have b : 0≤c := by unfold c; positivity
  have d : 0≤f := by unfold f; positivity
  refine ⟨6*(c*c*(c*(f*c*f)))+18*((c*f)*(f*c)*(c*c)),by positivity,?_⟩
  intro n M inst ε he q l u hu
  unfold clockContraction
  split
  next hs =>
    have h := periodic_two_time_bound (n:=n) (M:=M) p hu
    apply record_decay_bound _ _ b d b h (native_face_bound p he hs _)
    intro z
    simpa [recordBracket,pairSlice,c,F] using h.entry (energyIndex false z.1) (energyIndex false z.2)
  next => rw [norm_zero]; positivity

theorem clock_contraction_limit {ν ℓ : ℝ} (p : 0<ν)
    (ε : ℕ → ℝ) (m : ℕ → ℕ) [∀ n,NeZero (m n)] (he : ∀ n,0≤ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (hm : Tendsto m atTop atTop) (q l u : ℝ) (hu : 0≤u) :
    Tendsto (fun n => clockContraction n (m n) p (he n) q l u) atTop
      (𝓝 (averagedFour ν ℓ l q u)) := by
  apply Metric.tendsto_nhds.mpr
  intro η hη
  filter_upwards [(four_record_limit p hu ε m he scale hm l q).2 η hη] with n h
  obtain ⟨hs,b⟩ := h
  rw [clockContraction,dif_pos hs,dist_eq_norm]
  exact b

end
end SlabHeat3D
