import SlabHeat3D.UniformHarmonics
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

private theorem separating_grid (T : Finset ℤ) :
    ∃ M : ℕ,0<M ∧ ∀ i ∈ T,∀ j ∈ T,(i:ZMod M)=(j:ZMod M) → i=j := by
  let N := T.sup Int.natAbs
  refine ⟨2*N+1,by omega,?_⟩
  intro i hi j hj e
  by_contra ne
  have h := Int.natAbs_le_of_dvd_ne_zero
    ((ZMod.intCast_eq_intCast_iff_dvd_sub i j _).mp e) (sub_ne_zero.mpr (Ne.symm ne))
  have a : i.natAbs≤N := le_sup hi
  have b : j.natAbs≤N := le_sup hj
  omega

private theorem selected_coefficient {M : ℕ} [NeZero M] (T : Finset ℤ)
    (sep : ∀ i ∈ T,∀ j ∈ T,(i:ZMod M)=(j:ZMod M) → i=j)
    (c : ℤ → ℂ) {n : ℤ} (hn : n∈T) :
    gridMean (n:ZMod M) (fun z => ∑ j ∈ T,c j*Complex.exp ((j:ℂ)*z*I))=c n := by
  unfold gridMean
  simp_rw [mul_sum]
  rw [sum_comm,Finset.sum_div]
  simp_rw [grid_selector]
  rw [sum_eq_single_of_mem n hn,if_pos rfl]
  exact fun j hj ne => if_neg (fun e => ne (sep j hj n hn e))

/-- Finite sample coefficients preserve holomorphy in all unsampled
variables. The auxiliary grid and retained set depend only on r and δ. -/
structure HarmonicRule (r δ : ℝ) where
  size : ℕ
  pos : 0<size
  modes : Finset ℤ
  weight : ℤ → ℝ
  nonneg : ∀ n,0≤weight n
  mass : (∑ n ∈ modes,weight n)≤spectralMass r
  estimate : ∀ {K : ℝ},0≤K → ∀ {f : ℂ → ℂ},StripData r K f →
    letI : NeZero size := ⟨pos.ne'⟩
    (∀ n ∈ modes,‖gridMean (n:ZMod size) f‖≤K*weight n) ∧
    ∀ t : ℝ,‖f t-∑ n ∈ modes,gridMean (n:ZMod size) f*harmonic n t‖≤K*δ

theorem finite_harmonic_rule {r δ : ℝ} (rp : 0<r) (dp : 0<δ) :
    Nonempty (HarmonicRule r δ) := by
  obtain ⟨S,tail⟩ := uniform_harmonic_tail rp (half_pos dp)
  let η := min 1 (δ/2)/(S.card+1:ℝ)
  have ep : 0<η := by unfold η; positivity
  have small : S.card*η≤min 1 (δ/2) := by
    have e : ((S.card:ℝ)+1)*η=min 1 (δ/2) := by unfold η; field_simp
    linarith only [e,ep]
  obtain ⟨U,fine⟩ := uniform_harmonic_tail rp ep
  let T := S ∪ U
  obtain ⟨M,mp,sep⟩ := separating_grid T
  letI : NeZero M := ⟨mp.ne'⟩
  have su : S⊆T := subset_union_left
  have us : U⊆T := subset_union_right
  let w := fun n => spectralWeight r n+η
  refine ⟨⟨M,mp,S,w,fun _ => add_nonneg (Real.exp_pos _).le ep.le,?_,?_⟩⟩
  · have sm : Summable (spectralWeight r) := summable_abs_exponential rp
    have b := sm.sum_le_tsum S (fun _ _ => (Real.exp_pos _).le)
    simp only [w,sum_add_distrib,sum_const,nsmul_eq_mul,spectralMass,spectralWeight]
    linarith only [b,small.trans (min_le_left ..)]
  · intro K kp f hf
    have close (n : ℤ) (hn : n∈S) : ‖gridMean (n:ZMod M) f-modeCoeff f n‖≤K*η := by
      rw [←selected_coefficient T sep (modeCoeff f) (su hn)]
      exact grid_mean_dist _ (fine T us kp hf)
    constructor
    · intro n hn
      unfold w spectralWeight
      rw [mul_add]
      linarith only [norm_sub_norm_le (gridMean (n:ZMod M) f) (modeCoeff f n),close n hn,
        mode_coefficient_decay rp hf n]
    · intro t
      apply (norm_sub_le_norm_sub_add_norm_sub _ (∑ n ∈ S,modeCoeff f n*harmonic n t) _).trans
      have half := tail S (Subset.refl _) kp hf t
      rw [norm_sub_rev (∑ n ∈ S,_),←sum_sub_distrib]
      have each (n : ℤ) (hn : n∈S) :
          ‖gridMean (n:ZMod M) f*harmonic n t-modeCoeff f n*harmonic n t‖≤K*η := by
        rw [←sub_mul,norm_mul,harmonic_norm,mul_one]; exact close n hn
      have e := (norm_sum_le _ _).trans (sum_le_sum each)
      simp only [sum_const,nsmul_eq_mul] at e
      linarith only [half,e,mul_le_mul_of_nonneg_left (small.trans (min_le_right ..)) kp]

end
end SlabHeat3D
