import SlabHeat3D.ForwardPort

/-! ARC-3D-001, line 31. At a fixed terminal time in the unbiased process,
the same signed left sums defining the localized stochastic integral recover
the original physical heat plus its time-integrated source. -/
namespace SlabHeat3D
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ProbabilityTheory BigOperators Topology
noncomputable section
variable {n M : ℕ} [NeZero M]

def forwardHeat (ν g ε d : ℝ) (T : ℝ≥0) (N : ℕ) (z : PreparedSample n M) : ℝ :=
  signedFaceSum (fun i => forwardPortHeat ν g ε d i T N z)

private theorem netTargetBias {ν g ε : ℝ} (hν : 0 < ν) (hg : 0 ≤ g) (hε : 0 ≤ ε)
    (d : ℝ) (hL : 0≤1+d/2) (hR : 0≤1-d/2) (T : ℝ≥0) (z : PreparedSample n M) :
    signedFaceSum (fun i => forwardPortTarget ν g ε d i T z) =
      recordQ ν g ε T (microPath ν g ε d z) + recordS T (microPath ν g ε d z) - area M*d*(T:ℝ)/2 := by
  let X := microPath ν g ε d z
  have hX : Continuous X := (preparedState_continuous hν hg hε d z).comp continuous_real_toNNReal
  let f := fun (i : BathPort M) u => portP i (X u)^2 - 1
  have hf (i) : Continuous (f i) := (((continuous_apply _).comp (continuous_snd.comp hX)).pow 2).sub continuous_const
  have hs (u) : sigma (X u).2 = signedFaceSum (fun i => f i u) := rfl
  have hint (i) : (∫ u in (0:ℝ)..T, f i u) = (∫ u in (0:ℝ)..T, portP i (X u)^2) - T := by
    have hc : Continuous (fun u => portP i (X u)^2) := (((continuous_apply _).comp (continuous_snd.comp hX)).pow 2)
    unfold f
    rw [intervalIntegral.integral_sub (hc.intervalIntegrable ..) intervalIntegrable_const]
    simp
  let corr := fun i : BathPort M => (if i.1 then d/2 else -(d/2))*(T:ℝ)
  have hp (i) : forwardPortTarget ν g ε d i T z = faceRecordHeat ν g ε T X i + (∫ u in (0:ℝ)..T, f i u) + corr i := by
    rw [hint]; unfold forwardPortTarget
    rcases i with ⟨side,a⟩; cases side
    · simp only [portAmp,corr,if_false,Bool.false_eq_true,Real.sq_sqrt (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hL),X]; ring
    · simp only [portAmp,corr,if_true,Real.sq_sqrt (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hR),X]; ring
  have hfS (s : Bool) : Continuous (fun u => ∑ a, f (s,a) u) := continuous_finset_sum _ (fun a _ => hf _)
  unfold recordS
  change _ = _ + (∫ u in (0:ℝ)..T, sigma (X u).2) - area M*d*(T:ℝ)/2
  simp_rw [hs]
  simp only [recordQ,hp,signedFaceSum,Finset.sum_add_distrib]
  rw [intervalIntegral.integral_div,intervalIntegral.integral_sub ((hfS false).intervalIntegrable ..)
    ((hfS true).intervalIntegrable ..)]
  rw [intervalIntegral.integral_finset_sum (fun i _ => (hf (false,i)).intervalIntegrable ..),
      intervalIntegral.integral_finset_sum (fun i _ => (hf (true,i)).intervalIntegrable ..)]
  simp [corr,area]; ring

theorem biased_forwardHeat_dyadic (hn : 0<n) {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε) (d : ℝ) (hL : 0≤1+d/2) (hR : 0≤1-d/2) (T : ℝ≥0) :
    ∀ᵐ z ∂preparedLaw n M ν g ε, Tendsto (fun k : ℕ => forwardHeat ν g ε d T (2^k) z) atTop
      (𝓝 (recordQ ν g ε T (microPath ν g ε d z) + recordS T (microPath ν g ε d z) - area M*d*(T:ℝ)/2)) := by
  filter_upwards [ae_all_iff.mpr (fun i : BathPort M => forwardPortHeat_dyadic hn hν hg hε d i T)] with z hz
  rw [← netTargetBias hν hg hε d hL hR T z]
  exact ((tendsto_finset_sum _ (fun a _ => hz (false,a))).sub
    (tendsto_finset_sum _ (fun a _ => hz (true,a)))).div_const 2

theorem forwardHeat_dyadic (hn : 0<n) {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε) (T : ℝ≥0) :
    ∀ᵐ z ∂preparedLaw n M ν g ε, Tendsto (fun k : ℕ => forwardHeat ν g ε 0 T (2^k) z) atTop
      (𝓝 (recordQ ν g ε T (microPath ν g ε 0 z) + recordS T (microPath ν g ε 0 z))) := by
  simpa using biased_forwardHeat_dyadic (M:=M) hn hν hg hε 0 (by norm_num) (by norm_num) T

private theorem gridHeat_at (t : ℕ →o ℝ≥0) (A : ℕ → BathPort M → PreparedSample n M → ℝ)
    (N : ℕ) (z : PreparedSample n M) :
    gridHeat t A N z = ∑ k ∈ Finset.range N, ∑ i, A k i z * (portBrownian i (t (k+1)) z - portBrownian i (t k) z) := by
  induction N with
  | zero => simp [gridHeat]
  | succ N ih =>
    simp only [gridHeat,Pi.add_apply,ih,Finset.sum_range_succ,gridStep,weightedBathStep,Finset.sum_apply,Pi.mul_apply,
      bathIncrement,add_tsub_cancel_of_le (t.monotone (Nat.le_succ N))]

theorem uniformHeatSum_eq_forward_of_record (ν g ε d : ℝ) (R T : ℝ≥0) {N : ℕ} (hN : 0 < N)
    (z : PreparedSample n M) (hrec : ∀ s ≤ T, ∀ i,
      boundedHeatWeight R ν g ε d s i z = heatWeight ν g ε d s i z) :
    uniformHeatSum ν g ε d R T N z = forwardHeat ν g ε d T N z := by
  let t := uniformHeatGrid T N
  have ht : t N = T := by
    change (N:ℝ≥0)*(T/N) = T
    have h : (N:ℝ≥0) ≠ 0 := by exact_mod_cast hN.ne'
    field_simp
  let V := fun k (i : BathPort M) => portAmp d i * faceMomentum ν g ε d (t k) i z *
    (portBrownian i (t (k+1)) z - portBrownian i (t k) z)
  have hl (k) (hk : k ∈ Finset.range N) :
      (∑ i, boundedHeatWeight R ν g ε d (t k) i z * (portBrownian i (t (k+1)) z-portBrownian i (t k) z)) =
        signedFaceSum (V k) := by
    rw [Fintype.sum_prod_type,Fintype.sum_bool]
    have hkt := (t.monotone (Finset.mem_range.mp hk).le).trans_eq ht
    simp_rw [hrec _ hkt]
    simp only [heatWeight,signedHeatFactor,portAmp,V,signedFaceSum,if_false,if_true,Bool.false_eq_true]
    simp_rw [show ∀ a b c : ℝ, -a/2*b*c = -(a*b*c)/2 by intros; ring,
      show ∀ a b c : ℝ, a/2*b*c = (a*b*c)/2 by intros; ring]
    simp only [← Finset.sum_div,Finset.sum_neg_distrib]; ring
  unfold uniformHeatSum; rw [gridHeat_at]
  change (∑ k ∈ Finset.range N, ∑ i, _ * (portBrownian i (t (k+1)) z-portBrownian i (t k) z)) = _
  rw [Finset.sum_congr rfl hl]
  unfold forwardHeat forwardPortHeat signedFaceSum
  rw [← Finset.sum_div,Finset.sum_sub_distrib,Finset.sum_comm (s:=Finset.range N),Finset.sum_comm (s:=Finset.range N)]

theorem biased_boundedHeatIntegral_eventually_eq_record (hn : 0<n) {ν g ε : ℝ} (hν : 0<ν)
    (hg : 0≤g) (hε : 0≤ε) (d : ℝ) (hL : 0≤1+d/2) (hR : 0≤1-d/2) (T : ℝ≥0) :
    ∀ᵐ z ∂preparedLaw n M ν g ε, ∀ᶠ r : ℕ in atTop,
      boundedHeatIntegral hν hg hε (r:ℝ≥0) T d z =
      recordQ ν g ε T (microPath ν g ε d z) + recordS T (microPath ν g ε d z) - area M*d*(T:ℝ)/2 := by
  let P := preparedLaw n M ν g ε
  let V := fun z : PreparedSample n M => recordQ ν g ε T (microPath ν g ε d z) + recordS T (microPath ν g ε d z) - area M*d*(T:ℝ)/2
  have hpow : Tendsto (fun k : ℕ => 2^k) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hrad (r : ℕ) : ∀ᵐ z ∂P, (∀ s ≤ T, ∀ i, boundedHeatWeight (r:ℝ≥0) ν g ε d s i z =
      heatWeight ν g ε d s i z) → boundedHeatIntegral hν hg hε (r:ℝ≥0) T d z = V z := by
    let R := (r:ℝ≥0)
    obtain ⟨j,hj,hseq⟩ := (tendstoInMeasure_of_tendsto_Lp
      ((uniformHeatL2_tendsto (n:=n) (M:=M) hν hg hε R T d).comp hpow)).exists_seq_tendsto_ae
    have he (k : ℕ) : ⇑(uniformHeatL2 (n:=n) (M:=M) hν hg hε R T d (2^(j k))) =ᵐ[P]
        uniformHeatSum ν g ε d R T (2^(j k)) := (uniformHeatSum_L2 hν hg hε R T d _).coeFn_toLp
    filter_upwards [hseq,ae_all_iff.mpr he,biased_forwardHeat_dyadic (M:=M) hn hν hg hε d hL hR T] with z hz hz' hforward
    intro hrec
    apply tendsto_nhds_unique hz
    apply (hforward.comp hj.tendsto_atTop).congr'
    exact Eventually.of_forall (fun k => ((hz' k).trans
      (uniformHeatSum_eq_forward_of_record ν g ε d R T (by positivity) z hrec)).symm)
  filter_upwards [ae_all_iff.mpr hrad] with z hz
  obtain ⟨R,hR⟩ := boundedHeatWeight_on_record hν hg hε d T z
  obtain ⟨K,hK⟩ := exists_nat_ge R
  exact eventually_atTop.mpr ⟨K,fun r hr => hz r (hR r (hK.trans (by exact_mod_cast hr)))⟩

theorem boundedHeatIntegral_eventually_eq_record (hn : 0<n) {ν g ε : ℝ} (hν : 0<ν)
    (hg : 0≤g) (hε : 0≤ε) (T : ℝ≥0) :
    ∀ᵐ z ∂preparedLaw n M ν g ε, ∀ᶠ r : ℕ in atTop,
      boundedHeatIntegral hν hg hε (r:ℝ≥0) T 0 z =
      recordQ ν g ε T (microPath ν g ε 0 z) + recordS T (microPath ν g ε 0 z) := by
  simpa using biased_boundedHeatIntegral_eventually_eq_record (M:=M) hn hν hg hε 0 (by norm_num) (by norm_num) T

end
end SlabHeat3D
