import SlabHeat3D.M4SelRiseOne

/-!
# M4: the window rise of the selected drift, any read pair

growing.tex, proof of le:gr-identities: one insertion term `E_σriseTen Y` of the rise,
propagated for the time `τ`, read by any pair `r₀≠r₁` with the drift on `r₀` or `r₁`. The pair
is two new legs (`rise_two_new`), one new and one old (`rise_one_old`, in either order) or two old
legs (`rise_two_old`):
`|⟨h,𝖣_{r₀r₁}(C^T)_qe^{τ𝖢}E_σriseTen Y⟩|≤K₂Φ₁(τ)³‖Y‖d(h)+(K₁Φ₂(τ)+P√P³)‖h‖A·brk(n,0)`
(`rise_any_pair`), under `TwoRd(Y,T,A)` and `τ≤T`.
-/

namespace SlabHeat3D
open Matrix Finset Function FiniteMin Tensor
open scoped BigOperators Matrix InnerProductSpace
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- The cost `Φ(τ)` of the propagated one-leg matrices (le:gr-cost). -/
def phiF (κ μ τ : ℝ) : ℝ := 4*(Real.exp 1*(2*(2*(τ*κ)/μ+2))^3+(2*(1+2/μ))^3)

theorem phiF_ge_one {κ μ τ : ℝ} (hκ : 0 ≤ κ) (hμ : 0<μ) (hτ : 0 ≤ τ) : 1 ≤ phiF κ μ τ := by
  unfold phiF
  have h0 : 0 ≤ 2/μ := by positivity
  have h1 : (1:ℝ) ≤ 1+2/μ := by linarith
  have h2 : (1:ℝ) ≤ (2*(1+2/μ))^3 := one_le_pow₀ (by linarith)
  have h3 : 0 ≤ Real.exp 1*(2*(2*(τ*κ)/μ+2))^3 := by positivity
  linarith

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
variable {ν ε : ℝ} (hν : 0<ν) (hε : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one hε hs
local notation "D" => energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs)

theorem epr_offCol (i : I) : offCol U false (fun i => some i) i=energyPositionRow U⁻¹ i := by
  simp only [offCol]; exact position_site_row _ i

theorem drift_epr (i : I) : D *ᵥ energyPositionRow U⁻¹ i=-offCol U true (fun i => some i) i := by
  simp only [offCol]
  rw [← position_site_row]; exact drift_position_sign hν zero_le_one hε hs i

/-- **Two old legs read, the drift on either.** -/
theorem rise_two_old (hn : 0<n) {τ : ℝ} (hτ : 0 ≤ τ) {d : ℕ} (σ : Equiv.Perm (Fin (d+3))) (m0 m1 : Fin d)
    (hm : m0 ≠ m1) (q : Fin 2) (dd : J) (Y : SlotArray J (d+1)) {T A : ℝ}
    (hY : TwoRd hν hε hs (WithLp.toLp 2 Y : Ten J (d+1)) T A) (hτT : τ ≤ T) (h : Ten J (d+3)) :
    |⟪h, pairD (fun i => energyPositionRow U⁻¹ i) (riseRest σ m0) (riseRest σ m1)
        (legOp (D)ᵀ (oldSlots σ ![m0,m1] q) (NormedSpace.exp (τ • cSum (j:=d+3) (D)ᵀ)
          (insJ (riseSlots σ) dd (fun _ l => energyPositionRow U⁻¹ l) (riseTen Y σ dd))))⟫_ℝ| ≤
      physRowConst ν*Real.sqrt (physRowConst ν^3)*‖h‖*(A*brk n 0) := by
  have hs2' : Injective (![m0,m1] : Fin 2 → Fin d) := by
    intro a b e; fin_cases a <;> fin_cases b <;> simp_all [eq_comm]
  set s := oldSlots σ ![m0,m1]
  have hs2 : Injective s := oldSlots_inj σ _ hs2'
  set a : I → J → ℝ := fun i => energyPositionRow U⁻¹ i
  set W := NormedSpace.exp (τ • cSum (j:=d+3) (D)ᵀ) (insJ (riseSlots σ) dd (fun _ l => a l) (riseTen Y σ dd))
  have hpair : |⟪h, pairD a (riseRest σ m0) (riseRest σ m1) (legOp (D)ᵀ (s q) W)⟫_ℝ| ≤
      ‖readML s hs2 (fun _ => a) h‖*‖readML s hs2 (fun _ => a) (legOp (D)ᵀ (s q) W)‖ := by
    rw [real_inner_comm]
    have := pairD_read_cs s hs2 dd a (legOp (D)ᵀ (s q) W) h
    rwa [mul_comm] at this
  refine hpair.trans ?_
  have hh := pair_h_read hν hε hs s hs2 h
  rw [readML_legOp,transpose_transpose]
  set C : Fin 2 → I → J → ℝ := fun k i => offCol U (decide (k=q)) (fun i => some i) i
  have ec : (setColM (fun _ => a) q fun i => D *ᵥ a i)=setColM C q (fun i => -C q i) := by
    funext k i
    by_cases hk : k=q
    · subst hk; simp [setColM,C,a,drift_epr hν hε hs]
    · simp [setColM,hk,C,a,epr_offCol hν hε hs]
  rw [ec,readML_negcol]
  have key := two_old_rd hν hε hs hn σ ![m0,m1] hs2' dd hτ (fun k => decide (k=q)) (fun _ i => some i)
    (fun _ i i' j h1 h2 => by simp_all) Y hY hτT
  have hP := physRowConst_nonneg ν
  refine (mul_le_mul hh key (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
  ring

end

variable {ν : ℝ}

set_option maxHeartbeats 1000000 in
/-- **Any read pair of the window rise.** -/
theorem rise_any_pair (hν : 0<ν) :
    ∃ K1 K2 κ1 μ1 κ2 μ2 : ℝ,0 ≤ K1 ∧ 0 ≤ K2 ∧ 0 ≤ κ1 ∧ 0<μ1 ∧ 0 ≤ κ2 ∧ 0<μ2 ∧
      ∀ (n M : ℕ) [NeZero M] {ε : ℝ} (hε : 0≤ε) (hs : 3*ε<ν^4),0<n →
      ∀ {τ : ℝ},0 ≤ τ → ∀ {d : ℕ} (σ : Equiv.Perm (Fin (d+3))) (r0 r1 : Fin (d+3)),r0 ≠ r1 →
      ∀ q : Fin (d+3),(q=r0 ∨ q=r1) →
      ∀ (dd : SlabCoord (Site n M)) (Y : SlotArray (SlabCoord (Site n M)) (d+1)) {T A : ℝ},
      TwoRd hν hε hs (WithLp.toLp 2 Y : Ten (SlabCoord (Site n M)) (d+1)) T A → τ ≤ T → 0 ≤ A →
      ∀ h : Ten (SlabCoord (Site n M)) (d+3),
      |⟪h, pairD (fun i => energyPositionRow (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹ i) r0 r1
          (legOp (energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs))ᵀ q
            (NormedSpace.exp (τ • cSum (j:=d+3) (energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs))ᵀ)
              (insJ (riseSlots σ) dd (fun _ l => energyPositionRow (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹ l)
                (riseTen Y σ dd))))⟫_ℝ| ≤
        K2*phiF κ1 μ1 τ^3*‖(WithLp.toLp 2 Y : Ten (SlabCoord (Site n M)) (d+1))‖*
            dRead (hartreeEnergyRoot n M hν zero_le_one hε hs) h+
          (K1*phiF κ2 μ2 τ+physRowConst ν*Real.sqrt (physRowConst ν^3))*‖h‖*(A*brk n 0) := by
  obtain ⟨K2,κ1,μ1,hK2,hκ1,hμ1,b2⟩ := rise_two_new hν
  obtain ⟨K1,κ2,μ2,hK1,hκ2,hμ2,b1⟩ := rise_one_old hν
  refine ⟨K1,K2,κ1,μ1,κ2,μ2,hK1,hK2,hκ1,hμ1,hκ2,hμ2,
    fun n M _ ε hε hs hn τ hτ d σ r0 r1 hr q hq dd Y T A hY hτT hA h => ?_⟩
  set a : Site n M → SlabCoord (Site n M) → ℝ := fun i => energyPositionRow (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹ i
  set W := NormedSpace.exp (τ • cSum (j:=d+3) (energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs))ᵀ)
    (insJ (riseSlots σ) dd (fun _ l => a l) (riseTen Y σ dd))
  set X2 := K2*phiF κ1 μ1 τ^3*‖(WithLp.toLp 2 Y : Ten (SlabCoord (Site n M)) (d+1))‖*
    dRead (hartreeEnergyRoot n M hν zero_le_one hε hs) h
  set X1 := (K1*phiF κ2 μ2 τ+physRowConst ν*Real.sqrt (physRowConst ν^3))*‖h‖*(A*brk n 0)
  have hP := physRowConst_nonneg ν
  have hbrk := brk_nonneg n (le_refl (0:ℝ))
  have hd : 0 ≤ dRead (hartreeEnergyRoot n M hν zero_le_one hε hs) h :=
    Real.iSup_nonneg fun _ => by split_ifs <;> positivity
  have hX2 : 0 ≤ X2 := by have := phiF_ge_one hκ1 hμ1 hτ; positivity
  have hX1 : 0 ≤ X1 := by have := phiF_ge_one hκ2 hμ2 hτ; positivity
  have toX1 : ∀ B,B ≤ K1*phiF κ2 μ2 τ*‖h‖*(A*brk n 0) → B ≤ X2+X1 := fun B hB => by
    refine hB.trans ?_
    have : 0 ≤ physRowConst ν*Real.sqrt (physRowConst ν^3)*‖h‖*(A*brk n 0) := by positivity
    simp only [X1,add_mul]; linarith
  have toX0 : ∀ B,B ≤ physRowConst ν*Real.sqrt (physRowConst ν^3)*‖h‖*(A*brk n 0) → B ≤ X2+X1 := fun B hB => by
    refine hB.trans ?_
    have : 0 ≤ K1*phiF κ2 μ2 τ*‖h‖*(A*brk n 0) := by have := phiF_ge_one hκ2 hμ2 hτ; positivity
    simp only [X1,add_mul]; linarith
  -- the ordered claim: the first leg is new or both are old
  have ordered : ∀ r0' r1' : Fin (d+3),r0' ≠ r1' → (r0' ∈ Set.range (riseSlots σ) ∨ r1' ∉ Set.range (riseSlots σ)) →
      ∀ q',(q'=r0' ∨ q'=r1') →
      |⟪h, pairD a r0' r1' (legOp (energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs))ᵀ q' W)⟫_ℝ| ≤ X2+X1 := by
    intro r0' r1' hr' hcase q' hq'
    by_cases m0 : r0' ∈ Set.range (riseSlots σ) <;> by_cases m1 : r1' ∈ Set.range (riseSlots σ)
    · obtain ⟨k1,e0⟩ := m0; obtain ⟨k2,e1⟩ := m1
      have hk : k1 ≠ k2 := fun e => hr' (by rw [← e0,← e1,e])
      subst e0 e1
      rcases hq' with rfl | rfl
      · exact (b2 n M hε hs hn hτ σ k1 k2 hk dd Y h).trans (le_add_of_nonneg_right hX1)
      · rw [pairD_swap]
        exact (b2 n M hε hs hn hτ σ k2 k1 hk.symm dd Y h).trans (le_add_of_nonneg_right hX1)
    · obtain ⟨k1,e0⟩ := m0
      obtain ⟨m,e1⟩ := old_slot σ m1
      subst e0 e1
      rcases hq' with rfl | rfl
      · exact toX1 _ (b1 n M hε hs hn hτ σ k1 m 0 dd Y hY hτT hA h)
      · exact toX1 _ (b1 n M hε hs hn hτ σ k1 m 1 dd Y hY hτT hA h)
    · exact absurd m1 (hcase.resolve_left m0)
    · obtain ⟨m0',e0⟩ := old_slot σ m0
      obtain ⟨m1',e1⟩ := old_slot σ m1
      have hm : m0' ≠ m1' := fun e => hr' (by rw [← e0,← e1,e])
      subst e0 e1
      rcases hq' with rfl | rfl
      · exact toX0 _ (rise_two_old hν hε hs hn hτ σ m0' m1' hm 0 dd Y hY hτT h)
      · exact toX0 _ (rise_two_old hν hε hs hn hτ σ m0' m1' hm 1 dd Y hY hτT h)
  by_cases hc : r0 ∈ Set.range (riseSlots σ) ∨ r1 ∉ Set.range (riseSlots σ)
  · exact ordered r0 r1 hr hc q hq
  · push Not at hc
    rw [pairD_swap]
    exact ordered r1 r0 hr.symm (Or.inl hc.2) q hq.symm

end SlabHeat3D
