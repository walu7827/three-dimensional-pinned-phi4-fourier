import SlabHeat3D.HeatMesh

/-! Exact subdivision of Brownian increments and the L² mesh limit of the
localized signed heat on each fixed finite interval. -/
namespace SlabHeat3D
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ProbabilityTheory BigOperators Topology
noncomputable section
variable {n M : ℕ} [NeZero M]

private def portSum (a b : ℝ≥0) (A : BathPort M → PreparedSample n M → ℝ) :=
  ∑ i, A i * (portBrownian i b - portBrownian i a)

private theorem portSum_chain (a b c : ℝ≥0) (A : BathPort M → PreparedSample n M → ℝ) :
    portSum a b A + portSum b c A = portSum a c A := by
  unfold portSum
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _
  ring

private theorem gridStep_eq (t : ℕ →o ℝ≥0) (A : ℕ → BathPort M → PreparedSample n M → ℝ) (k : ℕ) :
    gridStep t A k = portSum (t k) (t (k+1)) (A k) := by
  unfold gridStep weightedBathStep portSum bathIncrement
  rw [add_tsub_cancel_of_le (t.monotone (Nat.le_succ k))]
  rfl

def blockGrid (t : ℕ →o ℝ≥0) (L : ℕ) : ℕ →o ℝ≥0 :=
  ⟨fun k => t (k*L),fun _ _ h => t.monotone (Nat.mul_le_mul_right L h)⟩

theorem gridHeat_subdivision (t : ℕ →o ℝ≥0) {L : ℕ} (hL : 0 < L)
    (A : ℕ → BathPort M → PreparedSample n M → ℝ) (m : ℕ) :
    gridHeat t (fun k => A (k/L)) (m*L) = gridHeat (blockGrid t L) A m := by
  let U := gridHeat t (fun k => A (k/L))
  have hb (k j : ℕ) (hj : j ≤ L) : U (k*L+j) = U (k*L) + portSum (t (k*L)) (t (k*L+j)) (A k) := by
    induction j with
    | zero => simp [portSum]
    | succ j ih =>
      have hj' : j < L := hj
      have he : (k*L+j)/L = k := by rw [Nat.add_comm,Nat.mul_comm k L,Nat.add_mul_div_left _ _ hL,Nat.div_eq_of_lt hj',Nat.zero_add]
      change U (k*L+j) + gridStep t (fun k => A (k/L)) (k*L+j) = _
      rw [ih hj'.le,gridStep_eq,he,add_assoc,portSum_chain,Nat.add_assoc]
  induction m with
  | zero => simp [gridHeat]
  | succ m ih =>
    change U ((m+1)*L) = gridHeat (blockGrid t L) A m + gridStep (blockGrid t L) A m
    rw [Nat.succ_mul,hb m L le_rfl,show U (m*L) = _ from ih,gridStep_eq]
    simp [blockGrid,Nat.succ_mul]

def uniformHeatGrid (T : ℝ≥0) (N : ℕ) : ℕ →o ℝ≥0 :=
  ⟨fun k => (k:ℝ≥0) * (T/(N:ℝ≥0)),fun _ _ h => mul_le_mul_of_nonneg_right (by exact_mod_cast h) (zero_le _)⟩

private theorem uniform_block (T : ℝ≥0) (N L : ℕ) (hL : 0 < L) :
    blockGrid (uniformHeatGrid T (N*L)) L = uniformHeatGrid T N := by
  apply DFunLike.ext
  intro k
  change (↑(k*L):ℝ≥0) * (T/↑(N*L)) = (k:ℝ≥0)*(T/N)
  have h : (L:ℝ≥0) ≠ 0 := by exact_mod_cast hL.ne'
  push_cast
  by_cases hN : (N:ℝ≥0)=0
  · simp [hN]
  · field_simp

private theorem uniform_end (T : ℝ≥0) {N : ℕ} (hN : 0 < N) : uniformHeatGrid T N N = T := by
  change (N:ℝ≥0)*(T/N) = T
  have h : (N:ℝ≥0) ≠ 0 := by exact_mod_cast hN.ne'
  field_simp

private theorem uniform_tag_dist (T : ℝ≥0) (N L k : ℕ) (hL : 0 < L) :
    dist (uniformHeatGrid T (N*L) k) (uniformHeatGrid T (N*L) ((k/L)*L)) ≤ (T/(N:ℝ≥0):ℝ≥0) := by
  let t := uniformHeatGrid T (N*L)
  have he : t k = t ((k/L)*L) + t (k%L) := by
    change (k:ℝ≥0)*_ = _* _ + _*_
    rw [← add_mul,← Nat.cast_add]
    rw [Nat.mul_comm (k/L) L,Nat.div_add_mod]
  change dist (t k) (t ((k/L)*L)) ≤ _
  rw [he]
  have hd : dist (t ((k/L)*L) + t (k%L)) (t ((k/L)*L)) = (t (k%L):ℝ) := by
    change |((t ((k/L)*L) + t (k%L):ℝ≥0):ℝ) - (t ((k/L)*L):ℝ)| = _
    simp
  rw [hd]
  have he' : t L = T/(N:ℝ≥0) := by
    have h := DFunLike.congr_fun (uniform_block T N L hL) 1
    simpa [t,blockGrid,uniformHeatGrid] using h
  exact_mod_cast (t.monotone (Nat.mod_lt _ hL).le).trans_eq he'

def uniformHeatSum (ν g ε d : ℝ) (R T : ℝ≥0) (N : ℕ) : PreparedSample n M → ℝ :=
  gridHeat (uniformHeatGrid T N) (fun k => boundedHeatWeight R ν g ε d (uniformHeatGrid T N k)) N

variable {ν g ε : ℝ} (hν : 0 < ν) (hg : 0 ≤ g) (hε : 0 ≤ ε)
include hν hg hε
local notation "P" => preparedLaw n M ν g ε

theorem uniformHeat_refinement_error (R T : ℝ≥0) (d : ℝ) {b : ℝ} (hb : 0 < b) :
    ∃ δ > 0, ∀ N L : ℕ, 0 < N → 0 < L → (T:ℝ)/(N:ℝ) < δ →
      (∫ z, (uniformHeatSum ν g ε d R T (N*L) z - uniformHeatSum ν g ε d R T N z)^2 ∂P) ≤ (T:ℝ)*b := by
  obtain ⟨δ,hδ,hh⟩ := gridHeat_tags_error (n:=n) (M:=M) hν hg hε R T d hb
  refine ⟨δ,hδ,?_⟩
  intro N L hN hL hδN
  let t := uniformHeatGrid T (N*L)
  let v := fun k => t ((k/L)*L)
  let B := fun (u : ℝ≥0) => boundedHeatWeight (n:=n) (M:=M) R ν g ε d u
  have hend : t (N*L) = T := uniform_end _ (Nat.mul_pos hN hL)
  have H := hh t (N*L) t v hend.le (fun _ => le_rfl) (fun k => t.monotone (Nat.div_mul_le_self k L))
    (fun k _ => (uniform_tag_dist T N L k hL).trans_lt (by simpa using hδN))
  have ha : gridHeat t (fun k => B (v k)) (N*L) = uniformHeatSum ν g ε d R T N := by
    let A := fun k => B (blockGrid t L k)
    have he := gridHeat_subdivision t hL A N
    change gridHeat t (fun k => A (k/L)) (N*L) = _
    rw [he]
    dsimp only [A]
    rw [show blockGrid t L = uniformHeatGrid T N from uniform_block T N L hL]
    rfl
  change (∫ z, (uniformHeatSum ν g ε d R T (N*L) z - gridHeat t (fun k => B (v k)) (N*L) z)^2 ∂P) ≤ _ at H
  rwa [ha,hend] at H

theorem uniformHeatSum_L2 (R T : ℝ≥0) (d : ℝ) (N : ℕ) : MemLp (uniformHeatSum ν g ε d R T N) 2 P :=
  gridHeat_L2 hν hg hε (uniformHeatGrid T N)
    (fun k => boundedHeatWeight_measurable hν hg hε R d (uniformHeatGrid T N k))
    (fun k => boundedHeatWeight_L2 hν hg hε R d (uniformHeatGrid T N k)) N

def uniformHeatL2 (R T : ℝ≥0) (d : ℝ) (N : ℕ) : Lp ℝ 2 P :=
  (uniformHeatSum_L2 (n:=n) (M:=M) hν hg hε R T d N).toLp _

private theorem heat_dist_sq (R T : ℝ≥0) (d : ℝ) (i j : ℕ) :
    dist (uniformHeatL2 (n:=n) (M:=M) hν hg hε R T d i) (uniformHeatL2 hν hg hε R T d j)^2 =
      ∫ z, (uniformHeatSum ν g ε d R T i z - uniformHeatSum ν g ε d R T j z)^2 ∂P := by
  let H := uniformHeatL2 (n:=n) (M:=M) hν hg hε R T d
  have he (k : ℕ) : ⇑(H k) =ᵐ[P] uniformHeatSum ν g ε d R T k :=
    (uniformHeatSum_L2 hν hg hε R T d k).coeFn_toLp
  change dist (H i) (H j)^2 = _
  rw [dist_eq_norm,← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (H i) (H j),he i,he j] with z hz hi hj
  simp only [hz,Pi.sub_apply,hi,hj,real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs]

theorem uniformHeatL2_cauchy (R T : ℝ≥0) (d : ℝ) :
    CauchySeq (uniformHeatL2 (n:=n) (M:=M) hν hg hε R T d) := by
  let H := uniformHeatL2 (n:=n) (M:=M) hν hg hε R T d
  apply Metric.cauchySeq_iff.mpr
  intro e he
  let b := (e/2)^2/((T:ℝ)+1)
  have hT : 0 < (T:ℝ)+1 := by positivity
  have hb : 0 < b := by dsimp [b]; positivity
  have hmul : ((T:ℝ)+1)*b = (e/2)^2 := by dsimp [b]; field_simp
  obtain ⟨δ,hδ,herr⟩ := uniformHeat_refinement_error (n:=n) (M:=M) hν hg hε R T d hb
  obtain ⟨K,hK⟩ := eventually_atTop.mp ((tendsto_const_div_atTop_nhds_zero_nat (T:ℝ)).eventually_lt_const hδ)
  refine ⟨max K 1,?_⟩
  intro i hi j hj
  have hd (N L : ℕ) (hN : max K 1 ≤ N) (hL : 0 < L) : dist (H (N*L)) (H N) < e/2 := by
    have hz := herr N L (lt_of_lt_of_le Nat.zero_lt_one ((le_max_right ..).trans hN)) hL
      (hK N ((le_max_left ..).trans hN))
    rw [← heat_dist_sq hν hg hε] at hz
    change dist (H (N*L)) (H N)^2 ≤ (T:ℝ)*b at hz
    nlinarith [(show 0 ≤ dist (H (N*L)) (H N) from dist_nonneg)]
  have h₁ := hd i j hi (lt_of_lt_of_le Nat.zero_lt_one ((le_max_right ..).trans hj))
  have h₂ := hd j i hj (lt_of_lt_of_le Nat.zero_lt_one ((le_max_right ..).trans hi))
  rw [Nat.mul_comm j i] at h₂
  change dist (H i) (H j) < e
  linarith [dist_triangle_left (H i) (H j) (H (i*j))]

/-- The actual clipped two-face stochastic heat has a fixed-horizon L² limit
along uniform meshes of every size, on the original prepared probability space. -/
theorem boundedHeatIntegral_exists (R T : ℝ≥0) (d : ℝ) :
    ∃ H : Lp ℝ 2 P, Tendsto (uniformHeatL2 hν hg hε R T d) atTop (𝓝 H) :=
  cauchySeq_tendsto_of_complete (uniformHeatL2_cauchy hν hg hε R T d)

def boundedHeatIntegral (R T : ℝ≥0) (d : ℝ) : Lp ℝ 2 P :=
  (boundedHeatIntegral_exists (n:=n) (M:=M) hν hg hε R T d).choose

theorem uniformHeatL2_tendsto (R T : ℝ≥0) (d : ℝ) :
    Tendsto (uniformHeatL2 (n:=n) (M:=M) hν hg hε R T d) atTop (𝓝 (boundedHeatIntegral hν hg hε R T d)) :=
  (boundedHeatIntegral_exists hν hg hε R T d).choose_spec

theorem boundedHeatIntegral_mean (R T : ℝ≥0) (d : ℝ) :
    (∫ z, boundedHeatIntegral hν hg hε R T d z ∂P) = 0 := by
  letI := prepared_probability (n:=n) (M:=M) hν hg hε
  let c : Lp ℝ 2 P := (memLp_const (1:ℝ)).toLp _
  have hc : ⇑c =ᵐ[P] fun _ => (1:ℝ) := (memLp_const (p:=2) (1:ℝ)).coeFn_toLp
  have hi (X : Lp ℝ 2 P) : inner ℝ c X = ∫ z, X z ∂P := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hc] with z hz
    rw [hz]
    change X z * 1 = X z
    exact mul_one _
  have hN (N : ℕ) : inner ℝ c (uniformHeatL2 hν hg hε R T d N) = 0 := by
    rw [hi]
    have hh : ⇑(uniformHeatL2 (n:=n) (M:=M) hν hg hε R T d N) =ᵐ[P] uniformHeatSum ν g ε d R T N :=
      (uniformHeatSum_L2 hν hg hε R T d N).coeFn_toLp
    rw [integral_congr_ae hh]
    let t := uniformHeatGrid T N
    have hm := boundedGridHeat_martingale (n:=n) (M:=M) hν hg hε t R d
    have he := hm.condExp_ae_eq (Nat.zero_le N)
    rw [← integral_condExp ((sampledBathFiltration n M t).le 0)]
    exact (integral_congr_ae he).trans (by simp [gridHeat])
  have ht := (continuous_const.inner continuous_id : Continuous (fun X : Lp ℝ 2 P => inner ℝ c X)).continuousAt.tendsto.comp
    (uniformHeatL2_tendsto hν hg hε R T d)
  rw [← hi]
  apply tendsto_nhds_unique ht
  exact tendsto_const_nhds.congr (fun N => (hN N).symm)

end
end SlabHeat3D
