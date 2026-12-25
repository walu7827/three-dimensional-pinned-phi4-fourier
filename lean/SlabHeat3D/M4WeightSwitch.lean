import SlabHeat3D.M4RetAllS
import SlabHeat3D.M4Ret2Schur
import SlabHeat3D.M4DirWtCmp
import SlabHeat3D.M4RecF
import SlabHeat3D.M4WeightLocA

/-!
# M4, le:dir-return: changing the weight in the descent

The weight of the slab energy is `S_s=S_{loc}+τn^{-1}sym∑hcorr`, and only `S_{loc}` is local in the slab
distance (`sloc_cloc`). The descent errors `‖nε𝖣^↓\mathcal S Z_{i+1}+b_0∫_0^TG_S Z_i‖` of `S_s` are those of
`S_{loc}` up to the weight difference: `retG_sub` bounds `‖G_S(t)-G_{S'}(t)‖` by `‖S-S'‖` (the kernel
`K(SE)E^T` changes by `3a^2‖S-S'‖(a^2σ)^2`, `retW_wdiff_entry`), and `desc_switch` adds the two
differences. For `S-S'=O(1/n)` both are `n`-small.
-/

namespace SlabHeat3D
open Matrix Finset Function FiniteMin Tensor EulerSum
open scoped BigOperators Matrix Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

/-- **The return kernel moves with the weight.** -/
theorem retG_sub {Sw Sw' Dt : Matrix J J ℝ} {Ur : Matrix I I ℝ} (i : ℕ) {t a σ : ℝ} (ha : ‖Ur⁻¹‖ ≤ a)
    (hσ : 0 ≤ σ) (hS : ‖Sw‖ ≤ σ) (hS' : ‖Sw'‖ ≤ σ) (hE : ‖flowMat Dt t‖ ≤ 1) :
    ‖retG Sw Dt Ur i t-retG Sw' Dt Ur i t‖ ≤
      6*((2*i+4:ℕ)*((2*i+4:ℕ)*(‖Sw-Sw'‖+3*(a^2*‖Sw-Sw'‖)*(a^2*σ)^2)*(max σ ((a^2*σ)^3))^(2*i+4-1))) := by
  set E := flowMat Dt t
  set K := (Matrix.of fun x y => newKer Ur⁻¹ (Sw*E) x y : Matrix J J ℝ)*Eᵀ
  set K' := (Matrix.of fun x y => newKer Ur⁻¹ (Sw'*E) x y : Matrix J J ℝ)*Eᵀ
  set c := max σ ((a^2*σ)^3)
  have ha0 : 0 ≤ a := (norm_nonneg _).trans ha
  have hc : 0 ≤ c := le_max_of_le_left hσ
  have hET : ‖Eᵀ‖ ≤ 1 := by rw [transpose_norm192]; exact hE
  have hSE : ∀ X : Matrix J J ℝ,‖X*E‖ ≤ ‖X‖ := fun X =>
    (Matrix.l2_opNorm_mul _ _).trans ((mul_le_mul_of_nonneg_left hE (norm_nonneg _)).trans_eq (mul_one _))
  have hK : ∀ X : Matrix J J ℝ,‖X‖ ≤ σ → ‖(Matrix.of fun x y => newKer Ur⁻¹ (X*E) x y : Matrix J J ℝ)*Eᵀ‖ ≤ c := by
    intro X hX
    rw [newKer_eq]
    refine (Matrix.l2_opNorm_mul _ _).trans ((mul_le_mul_of_nonneg_left hET (norm_nonneg _)).trans ?_)
    rw [mul_one]
    refine (ker_norm _ _).trans ((pow_le_pow_left₀ (by positivity) ?_ 3).trans (le_max_right _ _))
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) ha 2) ((hSE X).trans hX) (norm_nonneg _) (by positivity)
  have hdK : ‖K-K'‖ ≤ 3*(a^2*‖Sw-Sw'‖)*(a^2*σ)^2 := by
    simp only [K,K',newKer_eq]
    refine retW_wdiff_entry hσ ha hS hS' hE fun x y => ?_
    refine (entry_le_norm _ x y).trans ((line_norm _ _).trans ?_)
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) ha 2) (hSE _) (norm_nonneg _) (by positivity)
  set δ := ‖Sw-Sw'‖+3*(a^2*‖Sw-Sw'‖)*(a^2*σ)^2
  have hleg : ∀ h h' : Fin (2*i+4),‖update (fun _ => Sw) h K h'-update (fun _ => Sw') h K' h'‖ ≤ δ := by
    intro h h'
    have h0 : 0 ≤ 3*(a^2*‖Sw-Sw'‖)*(a^2*σ)^2 := by positivity
    by_cases e : h'=h
    · subst e; simp only [update_self]; linarith [hdK,norm_nonneg (Sw-Sw')]
    · simp only [update_of_ne e]; linarith [norm_nonneg (Sw-Sw')]
  have hb : ∀ (X : Matrix J J ℝ) (L : Matrix J J ℝ),‖X‖ ≤ σ → ‖L‖ ≤ c → ∀ h h' : Fin (2*i+4),‖update (fun _ => X) h L h'‖ ≤ c := by
    intro X L hX hL h h'
    by_cases e : h'=h
    · subst e; simp only [update_self]; exact hL
    · simp only [update_of_ne e]; exact hX.trans (le_max_left _ _)
  have hterm : ∀ h : Fin (2*i+4),‖prodOp (update (fun _ => Sw) h K)-prodOp (update (fun _ => Sw') h K')‖ ≤
      (2*i+4:ℕ)*δ*c^(2*i+4-1) := by
    intro h
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun W => ?_
    rw [ContinuousLinearMap.sub_apply]
    refine (prodOp_sub_norm _ _ hc (hb Sw K hS (hK Sw hS) h) (hb Sw' K' hS' (hK Sw' hS') h) W).trans ?_
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hc _)) (norm_nonneg _)
    refine (sum_le_sum fun h' _ => hleg h h').trans (le_of_eq ?_)
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have e : retG Sw Dt Ur i t-retG Sw' Dt Ur i t=
      (6:ℝ) • ∑ h,(prodOp (update (fun _ => Sw) h K)-prodOp (update (fun _ => Sw') h K')) := by
    unfold retG; rw [sum_sub_distrib,smul_sub]
  rw [e,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<6)]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ((sum_le_sum fun h _ => hterm h).trans (le_of_eq ?_)))
    (by norm_num)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

/-- The constant of `retG_sub`. -/
def retGK (i : ℕ) (a σ δ : ℝ) : ℝ :=
  6*((2*i+4:ℕ)*((2*i+4:ℕ)*(δ+3*(a^2*δ)*(a^2*σ)^2)*(max σ ((a^2*σ)^3))^(2*i+4-1)))

theorem retGK_mono (i : ℕ) {a σ δ δ' : ℝ} (ha : 0 ≤ a) (hσ : 0 ≤ σ) (h : δ ≤ δ') : retGK i a σ δ ≤ retGK i a σ δ' := by
  unfold retGK
  have : 0 ≤ (max σ ((a^2*σ)^3))^(2*i+4-1) := pow_nonneg (le_max_of_le_left hσ) _
  gcongr

theorem descL_le (A : Matrix I I ℝ) (d : ℕ) {ρ : ℝ} (hρ : ∀ x,‖riseL A d x‖ ≤ ρ*‖x‖) (hρ0 : 0 ≤ ρ) (x : Ten J (d+3)) :
    ‖descL A d x‖ ≤ ((d+3).factorial/(d+1).factorial)*ρ*‖x‖ := by
  unfold descL
  rw [ContinuousLinearMap.smul_apply,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_nonneg (by positivity),mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rw [LinearIsometryEquiv.norm_map]
  exact ContinuousLinearMap.opNorm_le_bound _ hρ0 hρ

variable {ν ε : ℝ} (hν : 0<ν) (hε : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one hε hs
local notation "D" => energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs)

/-- **The descent errors of two weights.** -/
theorem desc_switch (i : ℕ) {Ss Sl : Matrix J J ℝ} {σ T b0 : ℝ} (hT : 0 ≤ T) (hσ : 0 ≤ σ) (hSs : ‖Ss‖ ≤ σ)
    (hSl : ‖Sl‖ ≤ σ) (Y : Ten J (2*i+3+3)) (X : Ten J (2*i+4)) :
    ‖((n:ℝ)*ε) • descL U⁻¹ (2*i+3) (prodOp (fun _ => Ss) Y)+b0 • (∫ t in (0)..T,retG Ss (D)ᵀ U i t) X‖ ≤
      ‖((n:ℝ)*ε) • descL U⁻¹ (2*i+3) (prodOp (fun _ => Sl) Y)+b0 • (∫ t in (0)..T,retG Sl (D)ᵀ U i t) X‖+
      |(n:ℝ)*ε| *(((2*i+3+3).factorial/(2*i+3+1).factorial)*raiseCost ν (2*i+3)*
        ((2*i+3+3:ℕ)*‖Ss-Sl‖*σ^(2*i+3+3-1)*‖Y‖))+
      |b0| *(T*retGK i ‖U⁻¹‖ σ ‖Ss-Sl‖)*‖X‖ := by
  have hU : (U)ᵀ=U := energy_root_symm hν hε hs
  have hE : ∀ t ∈ Set.uIoc (0:ℝ) T,‖retG Ss (D)ᵀ U i t-retG Sl (D)ᵀ U i t‖ ≤ retGK i ‖U⁻¹‖ σ ‖Ss-Sl‖ := by
    intro t ht
    rw [Set.uIoc_of_le hT] at ht
    have h1 : ‖flowMat (D)ᵀ t‖ ≤ 1 := by rw [flowMat_eq]; exact oneLeg_norm hU ht.1.le
    exact retG_sub i le_rfl hσ hSs hSl h1
  have hint : ∀ S : Matrix J J ℝ,IntervalIntegrable (fun t => retG S (D)ᵀ U i t) MeasureTheory.volume 0 T :=
    fun S => (retG_cont S (D)ᵀ U i).intervalIntegrable _ _
  have hI : ‖(∫ t in (0)..T,retG Ss (D)ᵀ U i t)-∫ t in (0)..T,retG Sl (D)ᵀ U i t‖ ≤ T*retGK i ‖U⁻¹‖ σ ‖Ss-Sl‖ := by
    rw [← intervalIntegral.integral_sub (hint Ss) (hint Sl)]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const hE).trans (le_of_eq ?_)
    rw [sub_zero,abs_of_nonneg hT,mul_comm]
  have hP : ‖prodOp (fun _ => Ss) Y-prodOp (fun _ => Sl) Y‖ ≤ (2*i+3+3:ℕ)*‖Ss-Sl‖*σ^(2*i+3+3-1)*‖Y‖ := by
    refine (prodOp_sub_norm _ _ hσ (fun _ => hSs) (fun _ => hSl) Y).trans (le_of_eq ?_)
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hD := descL_le (U)⁻¹ (2*i+3) (riseL_le hν hε hs (2*i+3)) (by unfold raiseCost; positivity)
    (prodOp (fun _ => Ss) Y-prodOp (fun _ => Sl) Y)
  have e : ((n:ℝ)*ε) • descL U⁻¹ (2*i+3) (prodOp (fun _ => Ss) Y)+b0 • (∫ t in (0)..T,retG Ss (D)ᵀ U i t) X=
      (((n:ℝ)*ε) • descL U⁻¹ (2*i+3) (prodOp (fun _ => Sl) Y)+b0 • (∫ t in (0)..T,retG Sl (D)ᵀ U i t) X)+
      ((n:ℝ)*ε) • descL U⁻¹ (2*i+3) (prodOp (fun _ => Ss) Y-prodOp (fun _ => Sl) Y)+
      b0 • (((∫ t in (0)..T,retG Ss (D)ᵀ U i t)-∫ t in (0)..T,retG Sl (D)ᵀ U i t) X) := by
    rw [map_sub,ContinuousLinearMap.sub_apply,smul_sub,smul_sub]; abel
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add le_rfl ?_)) ?_)
  · rw [norm_smul,Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left (hD.trans ?_) (abs_nonneg _)
    have hr : 0 ≤ raiseCost ν (2*i+3) := Real.sqrt_nonneg _
    have hf : (0:ℝ) ≤ ((2*i+3+3).factorial:ℝ)/(2*i+3+1).factorial := by positivity
    exact mul_le_mul_of_nonneg_left hP (mul_nonneg hf hr)
  · rw [norm_smul,Real.norm_eq_abs,mul_assoc]
    exact mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right hI (norm_nonneg _))) (abs_nonneg _)

end
end SlabHeat3D
