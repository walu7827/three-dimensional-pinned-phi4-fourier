import SlabHeat3D.M4SelRiseSum
import SlabHeat3D.M4DescentRec
import SlabHeat3D.M4DuhSplit

/-!
# M4: the window rise of the selected drift, integrated over the window

growing.tex, proof of le:gr-identities and M4_WEAK_PLAN.md step (d): the sources born in the
last window `(r-T',r]` of the rise are `W=∫_{r-T'}^re^{(r-u)(n𝖢-s)}nε𝖱Y(u)du`, and the selected
drift reads `nε⟨h,𝖯W⟩`. With `t=n(r-u)` the two factors `nε` and `du=dt/n` combine to
`b_0=nε²`, and every time `t≤nT'` is bounded by `rise_selected`. So (`window_selected`)
`|nε∑_th_t𝖯(W)_t|≤|b_0|T'n·(d+1)2C(d+3,2)[K₂Φ₁(nT')³X d(h)+(K₁Φ₂(nT')+P√P³)‖h‖A·brk(n,0)]`
when `‖Y(u)‖≤X` and `TwoRd(Y(u),T₀,A)`, `nT'≤T₀`, on the window.
-/

namespace SlabHeat3D
open Matrix Finset Function FiniteMin Tensor
open scoped BigOperators Matrix InnerProductSpace
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

/-- The selected drift on real tensors, as an operator. -/
def selR {k : ℕ} (W B : Matrix I I ℝ) : Ten J (k+1) →L[ℝ] Ten J (k+1) :=
  ∑ s : LegPair (k+1),(pairD (fun i => energyPositionRow B i) (legOfPair s 0) (legOfPair s 1)).comp
    (∑ q ∈ s.val,legOp (energyDriftMatrix W)ᵀ q)

theorem sel_re {k : ℕ} (W B : Matrix I I ℝ) (h K : Ten J (k+1)) :
    (∑ t,h.ofLp t*(selectedDrift W B (cTen K) t).re)=⟪h, selR W B K⟫_ℝ := by
  simp only [selected_ten,cTen,Complex.ofReal_re,selR,ContinuousLinearMap.coe_sum',
    ContinuousLinearMap.coe_comp',Finset.sum_apply,Function.comp_apply]
  rw [PiLp.inner_apply]
  refine sum_congr rfl fun t _ => ?_
  simp only [RCLike.inner_apply,conj_trivial,map_sum]
  ring

theorem phiF_mono {κ μ τ τ' : ℝ} (hκ : 0 ≤ κ) (hμ : 0<μ) (hτ : 0 ≤ τ) (h : τ ≤ τ') : phiF κ μ τ ≤ phiF κ μ τ' := by
  unfold phiF
  have : 2*(2*(τ*κ)/μ+2) ≤ 2*(2*(τ'*κ)/μ+2) := by
    have : τ*κ ≤ τ'*κ := mul_le_mul_of_nonneg_right h hκ
    have : 2*(τ*κ)/μ ≤ 2*(τ'*κ)/μ := div_le_div_of_nonneg_right (by linarith) hμ.le
    linarith
  have h0 : 0 ≤ 2*(2*(τ*κ)/μ+2) := by positivity
  have := pow_le_pow_left₀ h0 this 3
  have := mul_le_mul_of_nonneg_left this (Real.exp_pos 1).le
  linarith

variable {ν : ℝ}

set_option maxHeartbeats 1000000 in
/-- **The window rise of the selected drift.** -/
theorem window_selected (hν : 0<ν) :
    ∃ K1 K2 κ1 μ1 κ2 μ2 : ℝ,0 ≤ K1 ∧ 0 ≤ K2 ∧ 0 ≤ κ1 ∧ 0<μ1 ∧ 0 ≤ κ2 ∧ 0<μ2 ∧
      ∀ (n M : ℕ) [NeZero M] {ε : ℝ} (hε : 0≤ε) (hs : 3*ε<ν^4),0<n →
      ∀ {d : ℕ} (Y : ℝ → Ten (SlabCoord (Site n M)) (d+1)),Continuous Y → (∀ u,SlotSymmetric (Y u).ofLp) →
      ∀ {r T' T0 A X s : ℝ},0 ≤ T' → (n:ℝ)*T' ≤ T0 → 0 ≤ A → 0 ≤ s → 0 ≤ X →
      (∀ u ∈ Set.Ioc (r-T') r,TwoRd hν hε hs (Y u) T0 A) → (∀ u ∈ Set.Ioc (r-T') r,‖Y u‖ ≤ X) →
      ∀ h : Ten (SlabCoord (Site n M)) (d+3),
      |(n:ℝ)*ε*∑ t,h.ofLp t*(selectedDrift (hartreeEnergyRoot n M hν zero_le_one hε hs)
          (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹
          (cTen (∫ u in (r-T')..r,NormedSpace.exp ((r-u) • ((n:ℝ) •
              cSum (j:=d+3) (energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs))ᵀ-s • 1))
            (((n:ℝ)*ε) • riseL (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹ d (Y u)))) t).re| ≤
        |(n:ℝ)*ε^2| *(T'*n)*(((d:ℝ)+1)*(2*((d+3).choose 2:ℕ))*
          (K2*phiF κ1 μ1 (n*T')^3*X*dRead (hartreeEnergyRoot n M hν zero_le_one hε hs) h+
            (K1*phiF κ2 μ2 (n*T')+physRowConst ν*Real.sqrt (physRowConst ν^3))*‖h‖*(A*brk n 0))) := by
  obtain ⟨K1,K2,κ1,μ1,κ2,μ2,hK1,hK2,hκ1,hμ1,hκ2,hμ2,hb⟩ := rise_selected hν
  refine ⟨K1,K2,κ1,μ1,κ2,μ2,hK1,hK2,hκ1,hμ1,hκ2,hμ2,
    fun n M _ ε hε hs hn d Y cY hY r T' T0 A X s hT' hT0 hA hs0 hX0 hRd hX h => ?_⟩
  set U := hartreeEnergyRoot n M hν zero_le_one hε hs
  set Xc : Ten (SlabCoord (Site n M)) (d+3) →L[ℝ] Ten (SlabCoord (Site n M)) (d+3) := cSum (energyDriftMatrix U)ᵀ
  set R := riseL U⁻¹ d
  set L := (innerSL ℝ h).comp (selR U U⁻¹ : Ten (SlabCoord (Site n M)) (d+3) →L[ℝ] _)
  have hn' : (0:ℝ)<n := Nat.cast_pos.2 hn
  set B := ((d:ℝ)+1)*(2*((d+3).choose 2:ℕ))*
    (K2*phiF κ1 μ1 (n*T')^3*X*dRead U h+(K1*phiF κ2 μ2 (n*T')+physRowConst ν*Real.sqrt (physRowConst ν^3))*‖h‖*(A*brk n 0))
  have cf : Continuous fun u => ((n:ℝ)*ε) • R (Y u) := (R.continuous.comp cY).const_smul _
  have ce : Continuous fun u : ℝ => NormedSpace.exp ((r-u) • ((n:ℝ) • Xc-s • 1)) :=
    (exp_cont _).comp (continuous_const.sub continuous_id)
  rw [sel_re]
  have e1 : ⟪h, selR U U⁻¹ (∫ u in (r-T')..r,NormedSpace.exp ((r-u) • ((n:ℝ) • Xc-s • 1)) (((n:ℝ)*ε) • R (Y u)))⟫_ℝ=
      ∫ u in (r-T')..r,L (NormedSpace.exp ((r-u) • ((n:ℝ) • Xc-s • 1)) (((n:ℝ)*ε) • R (Y u))) := by
    exact (ContinuousLinearMap.intervalIntegral_comp_comm L ((ce.clm_apply cf).intervalIntegrable _ _)).symm
  rw [e1]
  have hpt : ∀ u ∈ Set.uIoc (r-T') r,‖L (NormedSpace.exp ((r-u) • ((n:ℝ) • Xc-s • 1)) (((n:ℝ)*ε) • R (Y u)))‖ ≤
      |(n:ℝ)*ε| *B := by
    intro u hu
    rw [Set.uIoc_of_le (by linarith)] at hu
    have hτ : 0 ≤ (r-u)*n := mul_nonneg (by linarith [hu.2]) hn'.le
    have hτT : (r-u)*n ≤ n*T' := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left (by linarith [hu.1]) hn'.le
    have hb1 := hb n M hε hs hn hτ (Y u) (hY u) (twoRd_mono hν hε hs (le_trans hτT hT0) le_rfl (hRd u hu))
      le_rfl hA h
    rw [sel_re] at hb1
    rw [exp_level_split,ContinuousLinearMap.smul_apply,map_smul,map_smul,map_smul,Real.norm_eq_abs,
      smul_eq_mul,smul_eq_mul,abs_mul,abs_mul,abs_of_pos (Real.exp_pos _)]
    have hex : Real.exp (-(s*(r-u))) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [hu.2])
    have hB : |⟪h, selR U U⁻¹ (NormedSpace.exp (((r-u)*n) • Xc) (R (WithLp.toLp 2 (Y u).ofLp)))⟫_ℝ| ≤ B := by
      refine hb1.trans ?_
      have hd : 0 ≤ dRead U h := Real.iSup_nonneg fun _ => by split_ifs <;> positivity
      have p1 := phiF_mono hκ1 hμ1 hτ hτT
      have p2 := phiF_mono hκ2 hμ2 hτ hτT
      have q1 := phiF_ge_one hκ1 hμ1 hτ
      have q2 := phiF_ge_one hκ2 hμ2 hτ
      have hYX : ‖(WithLp.toLp 2 (Y u).ofLp : Ten (SlabCoord (Site n M)) (d+1))‖ ≤ X := hX u hu
      have hbrk := brk_nonneg n (le_refl (0:ℝ))
      have hP := physRowConst_nonneg ν
      refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
      · refine mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by linarith) p1 3) hK2) hYX (norm_nonneg _) (mul_nonneg hK2 (pow_nonneg (by linarith) 3))) hd
      · refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) (by positivity)
        linarith [mul_le_mul_of_nonneg_left p2 hK1]
    have hB0 : 0 ≤ B := (abs_nonneg _).trans hB
    simp only [L,ContinuousLinearMap.comp_apply,innerSL_apply_apply] at hB ⊢
    calc Real.exp (-(s*(r-u)))*(|(n:ℝ)*ε| *|⟪h, selR U U⁻¹ (NormedSpace.exp (((r-u)*n) • Xc) (R (Y u)))⟫_ℝ|)
        ≤ 1*(|(n:ℝ)*ε| *B) := mul_le_mul hex (mul_le_mul_of_nonneg_left hB (abs_nonneg _)) (by positivity) zero_le_one
      _ = |(n:ℝ)*ε| *B := one_mul _
  have hI := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  rw [Real.norm_eq_abs] at hI
  rw [abs_mul]
  have hB0 : 0 ≤ B := by
    have hd : 0 ≤ dRead U h := Real.iSup_nonneg fun _ => by split_ifs <;> positivity
    have hnT : 0 ≤ (n:ℝ)*T' := by positivity
    have := phiF_ge_one hκ1 hμ1 hnT; have := phiF_ge_one hκ2 hμ2 hnT
    have hbrk := brk_nonneg n (le_refl (0:ℝ)); have := physRowConst_nonneg ν
    positivity
  have hw : |r-(r-T')|=T' := by rw [sub_sub_cancel,abs_of_nonneg hT']
  rw [hw] at hI
  have h2 : |(n:ℝ)*ε| *(|(n:ℝ)*ε| *B*T')=|(n:ℝ)*ε^2| *(T'*n)*B := by
    rw [← mul_assoc,← mul_assoc,← abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ n*ε^2),
      abs_of_nonneg (by positivity : (0:ℝ) ≤ n*ε*(n*ε))]
    ring
  rw [← h2]
  exact mul_le_mul_of_nonneg_left hI (abs_nonneg _)

end

end SlabHeat3D
