import SlabHeat3D.GridHeat

/-! A finite-horizon mean-square error bound for changing the times at which
the localized original face momenta are read on a common deterministic mesh. -/
namespace SlabHeat3D
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ProbabilityTheory BigOperators
noncomputable section
variable {n M : ℕ} [NeZero M]
variable {ν g ε : ℝ} (hν : 0 < ν) (hg : 0 ≤ g) (hε : 0 ≤ ε)
local notation "P" => preparedLaw n M ν g ε
local notation "ℱ" => bathFiltration n M
include hν hg hε

theorem heatWeight_time_continuous (R : ℝ≥0) (d : ℝ) (i : BathPort M) (z : PreparedSample n M) :
    Continuous (fun s => boundedHeatWeight R ν g ε d s i z) := by
  have hp := (continuous_apply (heatSite (n:=n) i)).comp
    (continuous_snd.comp (preparedState_continuous hν hg hε d z))
  exact continuous_const.mul (continuous_const.max (continuous_const.min hp))

omit hν hg hε in
private theorem abs_boundedWeight (R : ℝ≥0) (d : ℝ) (i : BathPort M) (s : ℝ≥0) (z : PreparedSample n M) :
    |boundedHeatWeight R ν g ε d s i z| ≤ |signedHeatFactor d i| * (R:ℝ) := by
  rw [boundedHeatWeight,abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨le_max_left ..,
    max_le (by linarith [R.coe_nonneg]) (min_le_left ..)⟩) (abs_nonneg _)

def heatWeightError (n M : ℕ) [NeZero M] (ν g ε d : ℝ) (R : ℝ≥0) (su : ℝ≥0 × ℝ≥0) : ℝ :=
  ∑ i, ∫ z, (boundedHeatWeight R ν g ε d su.1 i z - boundedHeatWeight R ν g ε d su.2 i z)^2 ∂preparedLaw n M ν g ε

theorem heatWeightError_continuous (R : ℝ≥0) (d : ℝ) :
    Continuous (heatWeightError n M ν g ε d R) := by
  letI := prepared_probability (n:=n) (M:=M) hν hg hε
  apply continuous_finset_sum
  intro i _
  let B := fun s => boundedHeatWeight (n:=n) R ν g ε d s i
  let C := |signedHeatFactor d i| * (R:ℝ)
  have hm (s : ℝ≥0) : Measurable (B s) :=
    (boundedHeatWeight_measurable hν hg hε R d s i).mono ((bathFiltration n M).le s) le_rfl
  apply continuous_of_dominated (bound:=fun _ => (C+C)^2)
  · intro x; exact ((hm x.1).sub (hm x.2)).pow_const 2 |>.aestronglyMeasurable
  · intro x; filter_upwards with z
    have hab : |B x.1 z - B x.2 z| ≤ C+C := (abs_sub _ _).trans
      (add_le_add (abs_boundedWeight R d i x.1 z) (abs_boundedWeight R d i x.2 z))
    change ‖(B x.1 z - B x.2 z)^2‖ ≤ _
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    simpa only [sq_abs] using
      (pow_le_pow_left₀ (abs_nonneg _) hab 2)
  · exact integrable_const _
  · filter_upwards with z
    have hc := heatWeight_time_continuous hν hg hε R d i z
    exact ((hc.comp continuous_fst).sub (hc.comp continuous_snd)).pow 2

theorem heatWeightError_uniform (R T : ℝ≥0) (d : ℝ) {b : ℝ} (hb : 0 < b) :
    ∃ δ > 0, ∀ s ≤ T, ∀ u ≤ T, dist s u < δ → heatWeightError n M ν g ε d R (s,u) < b := by
  have hc := (isCompact_Icc (a:=(0:ℝ≥0)) (b:=T)).prod (isCompact_Icc (a:=(0:ℝ≥0)) (b:=T))
  obtain ⟨δ,hδ,hh⟩ := Metric.uniformContinuousOn_iff.mp
    (hc.uniformContinuousOn_of_continuous (heatWeightError_continuous (n:=n) (M:=M) hν hg hε R d).continuousOn) b hb
  refine ⟨δ,hδ,?_⟩
  intro s hs u hu hsu
  have h := hh (s,u) ⟨⟨zero_le _,hs⟩,⟨zero_le _,hu⟩⟩ (s,s) ⟨⟨zero_le _,hs⟩,⟨zero_le _,hs⟩⟩
    (by simpa [dist_prod_same_left,dist_comm] using hsu)
  rw [show heatWeightError n M ν g ε d R (s,s) = 0 by simp [heatWeightError],Real.dist_eq,sub_zero] at h
  exact (le_abs_self _).trans_lt h

omit hν hg hε in
theorem gridHeat_sub (t : ℕ →o ℝ≥0) (A B : ℕ → BathPort M → PreparedSample n M → ℝ) (m : ℕ) :
    gridHeat t (fun k i => A k i-B k i) m = gridHeat t A m-gridHeat t B m := by
  induction m with
  | zero => simp [gridHeat]
  | succ m ih =>
    simp only [gridHeat,ih,gridStep,weightedBathStep,sub_mul,Finset.sum_sub_distrib]
    abel

theorem gridHeat_tags_error (R T : ℝ≥0) (d : ℝ) {b : ℝ} (hb : 0 < b) :
    ∃ δ > 0, ∀ (t : ℕ →o ℝ≥0) (m : ℕ) (r v : ℕ → ℝ≥0), t m ≤ T →
      (∀ k, r k ≤ t k) → (∀ k, v k ≤ t k) → (∀ k < m, dist (r k) (v k) < δ) →
      (∫ z, ((gridHeat t (fun k => boundedHeatWeight R ν g ε d (r k)) m z) -
        gridHeat t (fun k => boundedHeatWeight R ν g ε d (v k)) m z)^2 ∂P) ≤ (t m:ℝ)*b := by
  obtain ⟨δ,hδ,hu⟩ := heatWeightError_uniform (n:=n) (M:=M) hν hg hε R T d hb
  refine ⟨δ,hδ,?_⟩
  intro t m r v hT hr hv hdist
  let B := fun (s : ℝ≥0) => boundedHeatWeight (n:=n) (M:=M) R ν g ε d s
  let A := fun (k : ℕ) (i : BathPort M) => B (r k) i-B (v k) i
  have hm (k i) : Measurable[ℱ (t k)] (A k i) :=
    ((boundedHeatWeight_measurable hν hg hε R d (r k) i).mono ((bathFiltration n M).mono (hr k)) le_rfl).sub
    ((boundedHeatWeight_measurable hν hg hε R d (v k) i).mono ((bathFiltration n M).mono (hv k)) le_rfl)
  have hL (k i) : MemLp (A k i) 2 P := (boundedHeatWeight_L2 hν hg hε R d (r k) i).sub
    (boundedHeatWeight_L2 hν hg hε R d (v k) i)
  have he := gridHeat_isometry hν hg hε t hm hL m
  rw [gridHeat_sub t (fun k => B (r k)) (fun k => B (v k)) m] at he
  apply he.trans_le
  have hsum (N : ℕ) : (∑ k ∈ Finset.range N, ((t (k+1)-t k : ℝ≥0):ℝ) * b) = ((t N:ℝ)-(t 0:ℝ))*b := by
    induction N with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ,ih,NNReal.coe_sub (t.monotone (Nat.le_succ _))]
      ring
  apply le_trans (Finset.sum_le_sum (g:=fun k => ((t (k+1)-t k : ℝ≥0):ℝ)*b) ?_)
  · rw [hsum]; exact mul_le_mul_of_nonneg_right (sub_le_self _ (t 0).coe_nonneg) hb.le
  intro k hk
  have hkm := Finset.mem_range.mp hk
  have hkT := (t.monotone hkm.le).trans hT
  rw [integral_const_mul,integral_finset_sum _ (fun i _ => (hL k i).integrable_sq)]
  exact mul_le_mul_of_nonneg_left (hu _ ((hr k).trans hkT) _ ((hv k).trans hkT) (hdist k hkm)).le
    (NNReal.coe_nonneg _)

end
end SlabHeat3D
