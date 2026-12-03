import SlabHeat3D.HeatStep

/-! Deterministic partitions, including zero-length intervals. This is the
discrete martingale and its exact isometry before taking any mesh limit. -/
namespace SlabHeat3D
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ProbabilityTheory BigOperators
noncomputable section
variable {n M : ℕ} [NeZero M]

def sampledBathFiltration (n M : ℕ) [NeZero M] (t : ℕ →o ℝ≥0) :
    Filtration ℕ (inferInstance : MeasurableSpace (PreparedSample n M)) :=
  ⟨fun k => bathFiltration n M (t k), fun _ _ hij => (bathFiltration n M).mono (t.monotone hij),
    fun k => (bathFiltration n M).le (t k)⟩

def gridStep (t : ℕ →o ℝ≥0) (A : ℕ → BathPort M → PreparedSample n M → ℝ) (k : ℕ) :=
  weightedBathStep (t k) (t (k+1)-t k) (A k)

def gridHeat (t : ℕ →o ℝ≥0) (A : ℕ → BathPort M → PreparedSample n M → ℝ) :
    ℕ → PreparedSample n M → ℝ
  | 0 => 0
  | k+1 => gridHeat t A k + gridStep t A k

variable {ν g ε : ℝ} (hν : 0 < ν) (hg : 0 ≤ g) (hε : 0 ≤ ε)
variable (t : ℕ →o ℝ≥0) {A : ℕ → BathPort M → PreparedSample n M → ℝ}
local notation "P" => preparedLaw n M ν g ε
local notation "ℱ" => bathFiltration n M
include hν hg hε

theorem gridHeat_adapted (hm : ∀ (k : ℕ) (i : BathPort M), Measurable[ℱ (t k)] (A k i)) : Adapted (sampledBathFiltration n M t) (gridHeat t A) := by
  intro k
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    have hk := t.monotone (Nat.le_succ k)
    refine (ih.mono ((bathFiltration n M).mono hk) le_rfl).add ?_
    change Measurable[ℱ (t (k+1))] (∑ i, A k i * bathIncrement i (t k) (t (k+1)-t k))
    rw [show (∑ i, A k i * bathIncrement i (t k) (t (k+1)-t k)) = (fun z => ∑ i, A k i z * bathIncrement i (t k) (t (k+1)-t k) z) by ext; simp]
    apply Finset.measurable_sum
    intro i _
    apply ((hm k i).mono ((bathFiltration n M).mono hk) le_rfl).mul
    have hi := (portBrownian_filtered (n:=n) hν hg hε i).stronglyAdapted.adapted
    unfold bathIncrement
    rw [add_tsub_cancel_of_le hk]
    exact (hi (t (k+1))).sub ((hi (t k)).mono ((bathFiltration n M).mono hk) le_rfl)

theorem gridHeat_L2 (hm : ∀ (k : ℕ) (i : BathPort M), Measurable[ℱ (t k)] (A k i))
    (hL : ∀ (k : ℕ) (i : BathPort M), MemLp (A k i) 2 P) (k : ℕ) : MemLp (gridHeat t A k) 2 P := by
  induction k with
  | zero => exact MemLp.zero
  | succ k ih => exact ih.add (weightedBathStep_L2 hν hg hε (t k) (t (k+1)-t k) (hm k) (hL k))

theorem gridHeat_martingale (hm : ∀ (k : ℕ) (i : BathPort M), Measurable[ℱ (t k)] (A k i))
    (hL : ∀ (k : ℕ) (i : BathPort M), MemLp (A k i) 2 P) : Martingale (gridHeat t A) (sampledBathFiltration n M t) P := by
  letI := prepared_probability (n:=n) (M:=M) hν hg hε
  have had := (gridHeat_adapted hν hg hε t hm).stronglyAdapted
  have hint (k) := (gridHeat_L2 hν hg hε t hm hL k).integrable (by norm_num)
  apply martingale_nat had hint
  intro k
  have hj := (weightedBathStep_L2 hν hg hε (t k) (t (k+1)-t k) (hm k) (hL k)).integrable (by norm_num)
  apply Filter.EventuallyEq.symm
  apply (condExp_add (hint k) hj (ℱ (t k))).trans
  rw [condExp_of_stronglyMeasurable ((bathFiltration n M).le (t k)) (had k) (hint k)]
  filter_upwards [weightedBathStep_condMean hν hg hε (t k) (t (k+1)-t k) (hm k) (hL k)] with z hz
  exact (congrArg (fun u => gridHeat t A k z + u) hz).trans (add_zero _)

theorem gridHeat_isometry (hm : ∀ (k : ℕ) (i : BathPort M), Measurable[ℱ (t k)] (A k i))
    (hL : ∀ (k : ℕ) (i : BathPort M), MemLp (A k i) 2 P) (m : ℕ) :
    (∫ z, (gridHeat t A m z)^2 ∂P) =
    ∑ k ∈ Finset.range m, ∫ z, ((t (k+1)-t k : ℝ≥0):ℝ) * ∑ i, (A k i z)^2 ∂P := by
  letI := prepared_probability (n:=n) (M:=M) hν hg hε
  induction m with
  | zero => simp [gridHeat]
  | succ k ih =>
    let H := gridHeat t A k
    let J := gridStep t A k
    let h := t (k+1)-t k
    have hmH : StronglyMeasurable[ℱ (t k)] H := (gridHeat_adapted hν hg hε t hm k).stronglyMeasurable
    have hH : MemLp H 2 P := gridHeat_L2 hν hg hε t hm hL k
    have hJ : MemLp J 2 P := weightedBathStep_L2 hν hg hε (t k) (t (k+1)-t k) (hm k) (hL k)
    have hc : Integrable (H*J) P := hH.integrable_mul hJ
    have hzero : P[H*J | ℱ (t k)] =ᵐ[P] 0 := by
      apply (condExp_mul_of_stronglyMeasurable_left hmH hc (hJ.integrable (by norm_num))).trans
      filter_upwards [weightedBathStep_condMean hν hg hε (t k) h (hm k) (hL k)] with z hz
      exact (congrArg (fun u => H z * u) hz).trans (mul_zero _)
    have cross : (∫ z, H z * J z ∂P) = 0 := by
      change (∫ z, (H*J) z ∂P) = 0
      rw [← integral_condExp ((bathFiltration n M).le (t k))]
      exact (integral_congr_ae hzero).trans (by simp)
    have sqJ : (∫ z, J z^2 ∂P) = ∫ z, (h:ℝ) * ∑ i, (A k i z)^2 ∂P := by
      change (∫ z, (J^2) z ∂P) = _
      rw [← integral_condExp ((bathFiltration n M).le (t k))]
      exact integral_congr_ae (weightedBathStep_condSquare hν hg hε (t k) h (hm k) (hL k))
    rw [Finset.sum_range_succ,← ih,← sqJ]
    change (∫ z, (H z + J z)^2 ∂P) = (∫ z, H z^2 ∂P) + ∫ z, J z^2 ∂P
    simp_rw [show ∀ a b : ℝ, (a+b)^2 = a^2 + 2*(a*b) + b^2 by intros; ring]
    have hc' : Integrable (fun z => 2*(H z*J z)) P := hc.const_mul 2
    have ha : Integrable (fun z => H z^2 + 2*(H z*J z)) P := hH.integrable_sq.add hc'
    rw [integral_add ha hJ.integrable_sq,integral_add hH.integrable_sq hc',integral_const_mul,cross]
    ring

theorem boundedGridHeat_martingale (R : ℝ≥0) (d : ℝ) :
    Martingale (gridHeat t (fun k => boundedHeatWeight R ν g ε d (t k))) (sampledBathFiltration n M t) P :=
  gridHeat_martingale hν hg hε t (fun k => boundedHeatWeight_measurable hν hg hε R d (t k))
    (fun k => boundedHeatWeight_L2 hν hg hε R d (t k))

theorem boundedGridHeat_isometry (R : ℝ≥0) (d : ℝ) (m : ℕ) :
    (∫ z, (gridHeat t (fun k => boundedHeatWeight R ν g ε d (t k)) m z)^2 ∂P) =
      ∑ k ∈ Finset.range m, ∫ z, ((t (k+1)-t k : ℝ≥0):ℝ) *
        ∑ i, (boundedHeatWeight R ν g ε d (t k) i z)^2 ∂P :=
  gridHeat_isometry hν hg hε t (fun k => boundedHeatWeight_measurable hν hg hε R d (t k))
    (fun k => boundedHeatWeight_L2 hν hg hε R d (t k)) m

end
end SlabHeat3D
