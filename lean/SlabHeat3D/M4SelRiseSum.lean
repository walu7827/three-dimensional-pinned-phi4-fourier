import SlabHeat3D.M4SelRiseAll
import SlabHeat3D.M4Glue

/-!
# M4: the selected drift of the propagated rise, at a fixed time

growing.tex, proof of le:gr-identities: the window term of the selected drift pairs the test
with `𝖯e^{τ𝖢}𝖱Y`. The selected drift on real tensors is
`𝖯K=∑_s𝖣_{s₀s₁}∑_{q∈s}(C^T)_qK` (`selected_ten`), the rise is
`𝖱Y=-(d+1)/(d+3)!∑_σE_σriseTen Y` (`rise_split`), and every pair and drift leg is bounded by
`rise_any_pair`. Summed (`rise_selected`):
`|∑_th_t𝖯(e^{τ𝖢}𝖱Y)_t|≤(d+1)·2·C(d+3,2)·[K₂Φ₁³‖Y‖d(h)+(K₁Φ₂+P√P³)‖h‖A·brk(n,0)]`.
-/

namespace SlabHeat3D
open Matrix Finset Function FiniteMin Tensor
open scoped BigOperators Matrix InnerProductSpace
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

/-- **The selected drift on real tensors.** -/
theorem selected_ten {k : ℕ} (W B : Matrix I I ℝ) (K : Ten J (k+1)) (a : Fin (k+1) → J) :
    selectedDrift W B (cTen K) a=cTen (∑ s : LegPair (k+1),pairD (fun i => energyPositionRow B i)
      (legOfPair s 0) (legOfPair s 1) (∑ q ∈ s.val,legOp (energyDriftMatrix W)ᵀ q K)) a := by
  have inner : ∀ s : LegPair (k+1),(fun t => ∑ q ∈ s.val,driftLeg W q (cTen K) t)=
      cTen (∑ q ∈ s.val,legOp (energyDriftMatrix W)ᵀ q K) := by
    intro s; funext t
    rw [cTen_sum]
    exact sum_congr rfl fun q _ => driftLeg_ten W q K t
  unfold selectedDrift
  rw [cTen_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [inner s,twoLeg_ten]
  rfl

theorem mem_pair_val {j : ℕ} (s : LegPair j) {q : Fin j} (hq : q ∈ s.val) : q=legOfPair s 0 ∨ q=legOfPair s 1 := by
  by_contra h
  push Not at h
  exact ((not_mem_pair s q).2 h) hq

theorem card_legPair (j : ℕ) : Fintype.card (LegPair j)=j.choose 2 := by
  rw [Fintype.card_coe,card_powersetCard,card_univ,Fintype.card_fin]

variable {ν : ℝ}

set_option maxHeartbeats 1000000 in
/-- **The selected drift of the propagated rise.** -/
theorem rise_selected (hν : 0<ν) :
    ∃ K1 K2 κ1 μ1 κ2 μ2 : ℝ,0 ≤ K1 ∧ 0 ≤ K2 ∧ 0 ≤ κ1 ∧ 0<μ1 ∧ 0 ≤ κ2 ∧ 0<μ2 ∧
      ∀ (n M : ℕ) [NeZero M] {ε : ℝ} (hε : 0≤ε) (hs : 3*ε<ν^4),0<n →
      ∀ {τ : ℝ},0 ≤ τ → ∀ {d : ℕ} (Y : SlotArray (SlabCoord (Site n M)) (d+1)),SlotSymmetric Y →
      ∀ {T A : ℝ},TwoRd hν hε hs (WithLp.toLp 2 Y : Ten (SlabCoord (Site n M)) (d+1)) T A → τ ≤ T → 0 ≤ A →
      ∀ h : Ten (SlabCoord (Site n M)) (d+3),
      |∑ t,h.ofLp t*(selectedDrift (hartreeEnergyRoot n M hν zero_le_one hε hs)
          (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹
          (cTen (NormedSpace.exp (τ • cSum (j:=d+3) (energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs))ᵀ)
            (riseL (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹ d (WithLp.toLp 2 Y)))) t).re| ≤
        ((d:ℝ)+1)*(2*((d+3).choose 2:ℕ))*
          (K2*phiF κ1 μ1 τ^3*‖(WithLp.toLp 2 Y : Ten (SlabCoord (Site n M)) (d+1))‖*
              dRead (hartreeEnergyRoot n M hν zero_le_one hε hs) h+
            (K1*phiF κ2 μ2 τ+physRowConst ν*Real.sqrt (physRowConst ν^3))*‖h‖*(A*brk n 0)) := by
  obtain ⟨K1,K2,κ1,μ1,κ2,μ2,hK1,hK2,hκ1,hμ1,hκ2,hμ2,hb⟩ := rise_any_pair hν
  refine ⟨K1,K2,κ1,μ1,κ2,μ2,hK1,hK2,hκ1,hμ1,hκ2,hμ2,
    fun n M _ ε hε hs hn τ hτ d Y hY T A hTA hτT hA h => ?_⟩
  set U := hartreeEnergyRoot n M hν zero_le_one hε hs
  set D := energyDriftMatrix U
  set a : Site n M → SlabCoord (Site n M) → ℝ := fun i => energyPositionRow U⁻¹ i
  set dd : SlabCoord (Site n M) := Sum.inl (Classical.arbitrary (Site n M))
  set Bd := K2*phiF κ1 μ1 τ^3*‖(WithLp.toLp 2 Y : Ten (SlabCoord (Site n M)) (d+1))‖*dRead U h+
    (K1*phiF κ2 μ2 τ+physRowConst ν*Real.sqrt (physRowConst ν^3))*‖h‖*(A*brk n 0)
  set Wσ := fun σ : Equiv.Perm (Fin (d+3)) => NormedSpace.exp (τ • cSum (j:=d+3) Dᵀ)
    (insJ (riseSlots σ) dd (fun _ l => a l) (riseTen Y σ dd))
  set c : ℝ := -((d:ℝ)+1)/((d+3).factorial:ℝ)
  have hK : NormedSpace.exp (τ • cSum (j:=d+3) Dᵀ) (riseL U⁻¹ d (WithLp.toLp 2 Y))=c • ∑ σ,Wσ σ := by
    have e : riseL U⁻¹ d (WithLp.toLp 2 Y)=(WithLp.toLp 2 (slotRaise U⁻¹ Y) : Ten (SlabCoord (Site n M)) (d+3)) := rfl
    rw [e,rise_split U⁻¹ hY dd,map_smul,map_sum]
  set K := NormedSpace.exp (τ • cSum (j:=d+3) Dᵀ) (riseL U⁻¹ d (WithLp.toLp 2 Y))
  have e1 : (∑ t,h.ofLp t*(selectedDrift U U⁻¹ (cTen K) t).re)=
      ⟪h, ∑ s : LegPair (d+3),pairD a (legOfPair s 0) (legOfPair s 1) (∑ q ∈ s.val,legOp Dᵀ q K)⟫_ℝ := by
    simp only [selected_ten,cTen,Complex.ofReal_re]
    rw [PiLp.inner_apply]
    exact sum_congr rfl fun t _ => by simp only [RCLike.inner_apply,conj_trivial]; ring
  rw [e1,hK]
  have e2 : ⟪h, ∑ s : LegPair (d+3),pairD a (legOfPair s 0) (legOfPair s 1)
      (∑ q ∈ s.val,legOp Dᵀ q (c • ∑ σ,Wσ σ))⟫_ℝ=
      c*∑ s : LegPair (d+3),∑ q ∈ s.val,∑ σ,⟪h, pairD a (legOfPair s 0) (legOfPair s 1) (legOp Dᵀ q (Wσ σ))⟫_ℝ := by
    simp only [map_smul,map_sum,inner_sum,inner_smul_right,smul_sum,mul_sum]
  rw [e2,abs_mul]
  have hBd : 0 ≤ Bd := by
    have hd : 0 ≤ dRead U h := Real.iSup_nonneg fun _ => by split_ifs <;> positivity
    have := phiF_ge_one hκ1 hμ1 hτ; have := phiF_ge_one hκ2 hμ2 hτ
    have := brk_nonneg n (le_refl (0:ℝ)); have := physRowConst_nonneg ν
    positivity
  have hterm : ∀ s : LegPair (d+3),∀ q ∈ s.val,∀ σ,
      |⟪h, pairD a (legOfPair s 0) (legOfPair s 1) (legOp Dᵀ q (Wσ σ))⟫_ℝ| ≤ Bd :=
    fun s q hq σ => hb n M hε hs hn hτ σ _ _ (legOfPair_ne s) q (mem_pair_val s hq) dd Y hTA hτT hA h
  have hsum : |∑ s : LegPair (d+3),∑ q ∈ s.val,∑ σ,⟪h, pairD a (legOfPair s 0) (legOfPair s 1) (legOp Dᵀ q (Wσ σ))⟫_ℝ| ≤
      ((d+3).choose 2:ℕ)*(2*(((d+3).factorial:ℕ)*Bd)) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have h1 : ∀ s : LegPair (d+3),|∑ q ∈ s.val,∑ σ,⟪h, pairD a (legOfPair s 0) (legOfPair s 1) (legOp Dᵀ q (Wσ σ))⟫_ℝ| ≤
        2*(((d+3).factorial:ℕ)*Bd) := by
      intro s
      refine (abs_sum_le_sum_abs _ _).trans ?_
      have h2 : ∀ q ∈ s.val,|∑ σ,⟪h, pairD a (legOfPair s 0) (legOfPair s 1) (legOp Dᵀ q (Wσ σ))⟫_ℝ| ≤
          ((d+3).factorial:ℕ)*Bd := by
        intro q hq
        refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun σ _ => hterm s q hq σ).trans (le_of_eq ?_))
        rw [sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]
      refine (sum_le_sum h2).trans (le_of_eq ?_)
      rw [sum_const,leg_pair_card,nsmul_eq_mul]; norm_num
    refine (sum_le_sum fun s _ => h1 s).trans (le_of_eq ?_)
    rw [sum_const,card_univ,card_legPair,nsmul_eq_mul]
  have hc : |c|=((d:ℝ)+1)/((d+3).factorial:ℝ) := by
    simp only [c,abs_div,abs_neg]
    rw [abs_of_pos (by positivity),abs_of_pos (by positivity)]
  rw [hc]
  have hf : (0:ℝ)<((d+3).factorial:ℝ) := by positivity
  refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans (le_of_eq ?_)
  field_simp

end

end SlabHeat3D
