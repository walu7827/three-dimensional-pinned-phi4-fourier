import SlabHeat3D.FaceHeat

/-! Fixed-time symmetric sums for exactly the original thermal impulse, with
no energy or momentum cutoff. The error estimate is per realized record. -/
namespace SlabHeat3D
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal BigOperators Topology
noncomputable section
variable {n M : ℕ} [NeZero M]

def symmetricPortHeat (ν g ε d : ℝ) (z : PreparedSample n M) (i : BathPort M)
    (τ : ℕ →o ℝ) (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.range N,
    ((portP i (microPath ν g ε d z (τ k))+portP i (microPath ν g ε d z (τ (k+1))))/2) *
      (bathImpulse ν g ε d z i (τ (k+1))-bathImpulse ν g ε d z i (τ k))

/-- On each original trajectory, symmetric endpoint sums of friction plus
Brownian impulse converge to the kinetic endpoint difference plus the
ordinary potential-gradient work. This holds for every vanishing mesh. -/
theorem symmetricPortHeat_approximates (hn : 0 < n) {ν g ε : ℝ} (hν : 0 < ν) (hg : 0 ≤ g)
    (hε : 0 ≤ ε) (d : ℝ) (z : PreparedSample n M) (i : BathPort M) (T : ℝ≥0)
    {e : ℝ} (he : 0 < e) :
    ∃ δ > 0, ∀ (τ : ℕ →o ℝ) (N : ℕ), τ 0=0 → τ N=T → (∀ k < N, τ (k+1)-τ k < δ) →
      |symmetricPortHeat ν g ε d z i τ N - faceRecordHeat ν g ε T (microPath ν g ε d z) i| < e := by
  let X := microPath ν g ε d z
  let p := fun u => portP i (X u)
  let F := fun u => portGrad ν g ε i (X u)
  let I := bathImpulse ν g ε d z i
  have hX : Continuous X := (preparedState_continuous hν hg hε d z).comp continuous_real_toNNReal
  have hp : Continuous p := (continuous_apply _).comp (continuous_snd.comp hX)
  have hF : Continuous F := (portGrad_continuous ν g ε i).comp hX
  obtain ⟨C,hC⟩ := (isCompact_Icc (a:=0) (b:=(T:ℝ))).exists_bound_of_continuousOn hF.continuousOn
  let b := e / ((T:ℝ)+1)
  let a := b / (|C|+1)
  have hb : 0 < b := by dsimp [b]; positivity
  have ha : 0 < a := by dsimp [a]; positivity
  have hab : a*(|C|+1) = b := by dsimp [a]; field_simp [show |C|+1 ≠ 0 by positivity]
  have hbe : b*((T:ℝ)+1) = e := by dsimp [b]; field_simp [show (T:ℝ)+1 ≠ 0 by positivity]
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (s:=Icc (0:ℝ) (T:ℝ)) hp.continuousOn) a ha
  refine ⟨δ,hδ,?_⟩
  intro τ N h0 hN hmesh
  let mid := fun k => (p (τ k)+p (τ (k+1)))/2
  let J := fun k => ∫ u in τ k..τ (k+1), p u*F u
  let G := fun k => mid k*(∫ u in τ k..τ (k+1), F u)
  have hmem (k) (hk : k ≤ N) : τ k ∈ Icc (0:ℝ) T :=
    ⟨h0 ▸ τ.monotone (Nat.zero_le k),hN ▸ τ.monotone hk⟩
  have higher (k) : τ k ≤ τ (k+1) := τ.monotone (Nat.le_succ _)
  have hstep (k) (hk : k < N) : I (τ (k+1))-I (τ k) =
      p (τ (k+1))-p (τ k) + ∫ u in τ k..τ (k+1), F u := by
    have h1 := prepared_bathImpulse hn hν hg hε d z i (hmem _ hk).1
    have h2 := prepared_bathImpulse hn hν hg hε d z i (hmem _ hk.le).1
    have h3 := intervalIntegral.integral_interval_sub_left (hF.intervalIntegrable (μ:=volume) 0 (τ (k+1)))
      (hF.intervalIntegrable (μ:=volume) 0 (τ k))
    change I (τ (k+1)) = p _-p 0+∫ u in (0:ℝ)..τ (k+1), F u at h1
    change I (τ k) = p _-p 0+∫ u in (0:ℝ)..τ k, F u at h2
    linarith only [h1,h2,h3]
  have hsum : symmetricPortHeat ν g ε d z i τ N = (p T^2/2 - p 0^2/2) + ∑ k ∈ Finset.range N, G k := by
    let E := fun k => (p (τ k))^2/2
    have hcell (k) (hk : k < N) : mid k*(I (τ (k+1))-I (τ k)) = E (k+1)-E k+G k := by
      rw [hstep k hk]; dsimp [mid,E,G]; ring
    change (∑ k ∈ Finset.range N, mid k*(I (τ (k+1))-I (τ k))) = _
    rw [Finset.sum_congr rfl (fun k hk => hcell k (Finset.mem_range.mp hk)),Finset.sum_add_distrib,
      Finset.sum_range_sub]
    simp only [E,h0,hN]
  have hJ : (∑ k ∈ Finset.range N, J k) = ∫ u in (0:ℝ)..T, p u * F u := by
    simpa only [J,h0,hN] using intervalIntegral.sum_integral_adjacent_intervals (a:=τ) (n:=N)
      (fun k _ => (hp.mul hF).intervalIntegrable (μ:=volume) (τ k) (τ (k+1)))
  have hdiff (k) (hk : k < N) : |G k-J k| ≤ b*(τ (k+1)-τ k) := by
    have hid : G k-J k = ∫ u in τ k..τ (k+1), mid k*F u - p u*F u := by
      have hf1 : IntervalIntegrable (fun u => mid k * F u) volume (τ k) (τ (k+1)) :=
        (continuous_const.mul hF).intervalIntegrable ..
      have hf2 : IntervalIntegrable (fun u => p u * F u) volume (τ k) (τ (k+1)) :=
        (hp.mul hF).intervalIntegrable ..
      rw [intervalIntegral.integral_sub hf1 hf2,intervalIntegral.integral_const_mul]
    rw [hid,← Real.norm_eq_abs]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a:=τ k) (b:=τ (k+1)) (C:=b)
      (f:=fun u => mid k*F u-p u*F u) (by
        intro u hu'
        rw [uIoc_of_le (higher k)] at hu'
        have hx : u ∈ Icc (0:ℝ) T := ⟨(hmem k hk.le).1.trans hu'.1.le,hu'.2.trans (hmem _ hk).2⟩
        have hleft := hu _ (hmem k hk.le) _ hx (by rw [Real.dist_eq,abs_sub_comm,abs_of_nonneg (by linarith [hu'.1])]; linarith [hmesh k hk,hu'.2])
        have hright := hu _ (hmem _ hk) _ hx (by rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hu'.2)]; linarith [hmesh k hk,hu'.1])
        rw [Real.dist_eq,abs_lt] at hleft hright
        have hmid : |mid k - p u| ≤ a := by rw [abs_le]; dsimp [mid]; constructor <;> linarith
        change ‖mid k * F u-p u*F u‖ ≤ b
        rw [Real.norm_eq_abs,← sub_mul,abs_mul]
        have hfu : |F u| ≤ |C| := (hC u hx).trans (le_abs_self _)
        exact (mul_le_mul hmid hfu (abs_nonneg _) ha.le).trans (by nlinarith [hab]))
    rwa [abs_of_nonneg (sub_nonneg.mpr (higher k))] at hbd
  have heq : symmetricPortHeat ν g ε d z i τ N - faceRecordHeat ν g ε T X i =
      ∑ k ∈ Finset.range N, (G k-J k) := by
    rw [hsum,Finset.sum_sub_distrib,hJ]
    change _ - ((p T^2 - p 0^2)/2 + _) = _
    ring
  rw [heq]
  apply (Finset.abs_sum_le_sum_abs _ _).trans_lt
  apply (Finset.sum_le_sum (fun k hk => hdiff k (Finset.mem_range.mp hk))).trans_lt
  rw [← Finset.mul_sum,Finset.sum_range_sub,hN,h0,sub_zero]
  linarith

def realHeatGrid (T : ℝ≥0) (N : ℕ) : ℕ →o ℝ :=
  ⟨fun k => (uniformHeatGrid T N k : ℝ), fun _ _ h => (uniformHeatGrid T N).monotone h⟩

theorem symmetricPortHeat_tendsto (hn : 0 < n) {ν g ε : ℝ} (hν : 0 < ν) (hg : 0 ≤ g) (hε : 0 ≤ ε)
    (d : ℝ) (z : PreparedSample n M) (i : BathPort M) (T : ℝ≥0) :
    Tendsto (fun N => symmetricPortHeat ν g ε d z i (realHeatGrid T N) N) atTop
      (𝓝 (faceRecordHeat ν g ε T (microPath ν g ε d z) i)) := by
  apply Metric.tendsto_atTop.mpr
  intro e he
  obtain ⟨δ,hδ,hs⟩ := symmetricPortHeat_approximates hn hν hg hε d z i T he
  obtain ⟨K,hK⟩ := eventually_atTop.mp ((tendsto_const_div_atTop_nhds_zero_nat (T:ℝ)).eventually_lt_const hδ)
  refine ⟨max K 1,?_⟩
  intro N hN
  have hn0 : (N:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Real.dist_eq]
  apply hs _ _ (by simp [realHeatGrid,uniformHeatGrid]) (by simp [realHeatGrid,uniformHeatGrid]; field_simp)
  intro k _
  have heq : realHeatGrid T N (k+1)-realHeatGrid T N k = (T:ℝ)/N := by simp [realHeatGrid,uniformHeatGrid]; ring
  rw [heq]; exact hK N ((le_max_left ..).trans hN)

theorem symmetricNetHeat_tendsto (hn : 0 < n) {ν g ε : ℝ} (hν : 0 < ν) (hg : 0 ≤ g) (hε : 0 ≤ ε)
    (d : ℝ) (z : PreparedSample n M) (T : ℝ≥0) :
    Tendsto (fun N => signedFaceSum (fun i => symmetricPortHeat ν g ε d z i (realHeatGrid T N) N))
      atTop (𝓝 (recordQ ν g ε T (microPath ν g ε d z))) := by
  have h (i : BathPort M) := symmetricPortHeat_tendsto hn hν hg hε d z i T
  exact ((tendsto_finset_sum _ (fun a _ => h (false,a))).sub
    (tendsto_finset_sum _ (fun a _ => h (true,a)))).div_const 2

/-- The time integral of the paper's signed Itô drift along the very same
record. This uses no differentiation with respect to temperature. -/
theorem integral_netDrift_record (d T : ℝ) (X : ℝ → Phase n M) (hc : Continuous X) :
    (∫ u in (0:ℝ)..T, netDrift d (X u).2) = T * area M * d / 2 - recordS T X := by
  have hs : Continuous (fun u => sigma (X u).2) := by unfold sigma; fun_prop
  simp_rw [netDrift_eq]
  rw [intervalIntegral.integral_sub intervalIntegrable_const (hs.intervalIntegrable ..),
    intervalIntegral.integral_const]
  simp only [sub_zero,smul_eq_mul,recordS]
  ring

end
end SlabHeat3D
