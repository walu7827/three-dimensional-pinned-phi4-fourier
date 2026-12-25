import SlabHeat3D.M4SelRisePair

/-!
# M4: the window rise of the selected drift, one new and one old leg read, either drift leg

growing.tex, proof of le:gr-identities: "When one new and one old leg are read and `i>0`, reading
the rise leg and the old leg at the previous level gains `n^{-1/2}`." The pair is the new slot
`σk₁` and the old slot `σ(m+3)`; the drift `(C^T)_q` sits on one of them.

* drift on the new leg: its column `a_i` becomes `Ca_i`, the coefficient of the base site is the
  entry of `Ch·(e^{τC}C)ᵀ·Chᵀ`, of offset norm `≤C_c²C_dΦ(τ)`;
* drift on the old leg: its column becomes `Ca_i=-b^{mom}_i` (`drift_position_sign`), the sign
  does not change the reading (`readML_negcol`), the coefficient is the entry of
  `Ch·(e^{τC})ᵀ·Chᵀ`.

In both cases (`rise_one_old`) `|⟨h,𝖣_s(C^T)_qe^{τ𝖢}E_σriseTen Y⟩|≤K·Φ(τ)·‖h‖·A·brk(n,0)` under
`TwoRd(Y,T,A)`, `τ≤T`, with `K` depending only on `ν`.
-/

namespace SlabHeat3D
open Matrix Finset Function FiniteMin Tensor
open scoped BigOperators Matrix InnerProductSpace
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {ν : ℝ}

set_option maxHeartbeats 1000000 in
/-- **One new and one old leg read, the drift on either.** -/
theorem rise_one_old (hν : 0<ν) :
    ∃ K κ μ : ℝ,0 ≤ K ∧ 0 ≤ κ ∧ 0<μ ∧ ∀ (n M : ℕ) [NeZero M] {ε : ℝ} (hε : 0≤ε) (hs : 3*ε<ν^4),0<n →
      ∀ {τ : ℝ},0 ≤ τ → ∀ {d : ℕ} (σ : Equiv.Perm (Fin (d+3))) (k1 : Fin 3) (m : Fin d) (q : Fin 2)
        (dd : SlabCoord (Site n M)) (Y : SlotArray (SlabCoord (Site n M)) (d+1)) {T A : ℝ},
      TwoRd hν hε hs (WithLp.toLp 2 Y : Ten (SlabCoord (Site n M)) (d+1)) T A → τ ≤ T → 0 ≤ A →
      ∀ h : Ten (SlabCoord (Site n M)) (d+3),
      |⟪h, pairD (fun i => energyPositionRow (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹ i)
          (riseSlots σ k1) (riseRest σ m)
          (legOp (energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs))ᵀ (oneOld σ k1 m q)
            (NormedSpace.exp (τ • cSum (j:=d+3) (energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs))ᵀ)
              (insJ (riseSlots σ) dd (fun _ l => energyPositionRow (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹ l)
                (riseTen Y σ dd))))⟫_ℝ| ≤
        K*(4*(Real.exp 1*(2*(2*(τ*κ)/μ+2))^3+(2*(1+2/μ))^3))*‖h‖*(A*brk n 0) := by
  obtain ⟨t,ht,L,hL,hdec⟩ := EulerSum.roots_decay215 hν
  obtain ⟨κ,μ,hκ,hμ,hflow⟩ := flow_locality hν
  set Cc := 4*(max L 1*(2*(1+1/t))^3)
  set Cd := 4*(max L 2*(2*(1+1/t))^3)
  have hCc : 0 ≤ Cc := by positivity
  have hCd : 0 ≤ Cd := by positivity
  set P := physRowConst ν
  have hP : 0 ≤ P := physRowConst_nonneg ν
  refine ⟨P*(Cc*Cc*max Cd 1)*P,κ,μ,by positivity,hκ,hμ,
    fun n M _ ε hε hs hn τ hτ d σ k1 m q dd Y T A hY hτT hA h => ?_⟩
  set U := hartreeEnergyRoot n M hν zero_le_one hε hs
  set D := energyDriftMatrix U
  set Φ := 4*(Real.exp 1*(2*(2*(τ*κ)/μ+2))^3+(2*(1+2/μ))^3)
  have hu : Uᵀ=U := root_symm (n:=n) (M:=M) hν zero_le_one hε hs
  have dU : ∀ i j,|U i j| ≤ L*Real.exp (-t*slabDistance i j) := fun i j => (hdec n M hε hs i j).1
  have dUi : ∀ i j,|U⁻¹ i j| ≤ L*Real.exp (-t*slabDistance i j) := fun i j => (hdec n M hε hs i j).2
  have dUiT : ∀ i j,|(U⁻¹)ᵀ i j| ≤ L*Real.exp (-t*slabDistance i j) := fun i j => by
    rw [transpose_apply,show slabDistance i j=slabDistance j i by unfold slabDistance; rw [slab_steps_symm]]
    exact dUi j i
  have oCh : offNorm (chartM U⁻¹ : Matrix (SlabCoord (Site n M)) _ ℝ) ≤ Cc := chart_off U⁻¹ ht dUi
  have oChT : offNorm (chartM U⁻¹ : Matrix (SlabCoord (Site n M)) _ ℝ)ᵀ ≤ Cc := by
    rw [chartM_transpose]; exact chart_off (U⁻¹)ᵀ ht dUiT
  have oDT : offNorm Dᵀ ≤ Cd := drift_offT U ht dU
  have eF : (flowMat D τ)ᵀ=oneLegMat U τ := by rw [flowMat_transpose]; ext b c; rfl
  have oFT : offNorm (flowMat D τ)ᵀ ≤ Φ := by
    rw [eF]
    exact offNorm_local _ (by positivity) hμ (fun b c => oneLegMat_le_one hu hτ b c)
      (fun b c => hflow n M hε hs hτ b c)
  have hΦ : 0 ≤ Φ := (offNorm_nonneg _).trans oFT
  set Ch : Matrix (SlabCoord (Site n M)) _ ℝ := chartM U⁻¹
  set a : Site n M → SlabCoord (Site n M) → ℝ := fun i => energyPositionRow U⁻¹ i
  have ea : ∀ i,a i=chartEntry U⁻¹ (.inl i) := fun i => funext fun c => (chart_row _ i c).symm
  have hepr : ∀ i,offCol U false (fun i => some i) i=a i := fun i => by
    simp only [offCol,a]; exact position_site_row _ i
  have hmom : ∀ i,D *ᵥ a i=-offCol U true (fun i => some i) i := fun i => by
    simp only [offCol,a,D,U]
    rw [← position_site_row]; exact drift_position_sign hν zero_le_one hε hs i
  set s := oneOld σ k1 m
  have hs2 : Injective s := oneOld_inj σ k1 m
  set W := NormedSpace.exp (τ • cSum (j:=d+3) Dᵀ) (insJ (riseSlots σ) dd (fun _ l => a l) (riseTen Y σ dd))
  have hpair : |⟪h, pairD a (riseSlots σ k1) (riseRest σ m) (legOp Dᵀ (s q) W)⟫_ℝ| ≤
      ‖readML s hs2 (fun _ => a) h‖*‖readML s hs2 (fun _ => a) (legOp Dᵀ (s q) W)‖ := by
    rw [real_inner_comm]
    have := pairD_read_cs s hs2 dd a (legOp Dᵀ (s q) W) h
    rwa [mul_comm] at this
  refine hpair.trans ?_
  have hh := pair_h_read hν hε hs s hs2 h
  rw [readML_legOp,transpose_transpose]
  -- the reading of the propagated rise with the drifted column
  have key : ‖readML s hs2 (setColM (fun _ => a) q fun i => D *ᵥ a i) W‖ ≤ offNorm Ch*max Cd 1*Φ*offNorm Chᵀ*P*(A*brk n 0) := by
    have hbrk := brk_nonneg n (le_refl (0:ℝ))
    fin_cases q
    · -- the drift on the new leg
      have ec : (setColM (fun _ => a) 0 fun i => D *ᵥ a i)=![fun i => D *ᵥ a i,fun i => offCol U false (fun i => some i) i] := by
        funext k i; fin_cases k <;> simp [setColM,hepr]
      simp only [Fin.zero_eta,Fin.isValue] at ec ⊢
      rw [ec]
      have hk : ∀ i l,energyPositionRow U⁻¹ l ⬝ᵥ mflow D τ (D *ᵥ a i)=(Ch*(flowMat D τ*D)ᵀ*Chᵀ) (.inl i) (.inl l) := by
        intro i l
        rw [← flowMat_mulVec,mulVec_mulVec,ea]; exact km_entry U⁻¹ _ i l
      refine (one_old_slab hν hε hs hn σ k1 m dd hτ _ false _ (fun i i' j h1 h2 => by simp_all) _ hk Y hY hτT hA).trans ?_
      have o1 : offNorm (Ch*(flowMat D τ*D)ᵀ*Chᵀ) ≤ offNorm Ch*max Cd 1*Φ*offNorm Chᵀ := by
        rw [transpose_mul]
        refine (offNorm_mul _ _).trans (mul_le_mul_of_nonneg_right ?_ (offNorm_nonneg _))
        refine (offNorm_mul _ _).trans ?_
        rw [mul_assoc (offNorm Ch)]
        refine mul_le_mul_of_nonneg_left ((offNorm_mul _ _).trans ?_) (offNorm_nonneg _)
        exact mul_le_mul (oDT.trans (le_max_left _ _)) oFT (offNorm_nonneg _) (by positivity)
      have := mul_le_mul_of_nonneg_right o1 (mul_nonneg hP (mul_nonneg hA hbrk))
      exact le_of_eq_of_le (by ring) (this.trans_eq (by ring))
    · -- the drift on the old leg: a sign on the momentum column
      have ec : (setColM (fun _ => a) 1 fun i => D *ᵥ a i)=
          setColM ![a,fun i => offCol U true (fun i => some i) i] 1
            (fun i => -(![a,fun i => offCol U true (fun i => some i) i] : Fin 2 → _ → _ → ℝ) 1 i) := by
        funext k i; fin_cases k <;> simp [setColM,hmom]
      simp only [Fin.mk_one,Fin.isValue] at ec ⊢
      rw [ec,readML_negcol]
      have hk : ∀ i l,energyPositionRow U⁻¹ l ⬝ᵥ mflow D τ (a i)=(Ch*(flowMat D τ)ᵀ*Chᵀ) (.inl i) (.inl l) := by
        intro i l
        rw [← flowMat_mulVec,ea]; exact km_entry U⁻¹ _ i l
      refine (one_old_slab hν hε hs hn σ k1 m dd hτ _ true _ (fun i i' j h1 h2 => by simp_all) _ hk Y hY hτT hA).trans ?_
      have o1 : offNorm (Ch*(flowMat D τ)ᵀ*Chᵀ) ≤ offNorm Ch*max Cd 1*Φ*offNorm Chᵀ := by
        refine (offNorm_mul _ _).trans (mul_le_mul_of_nonneg_right ?_ (offNorm_nonneg _))
        refine (offNorm_mul _ _).trans ?_
        rw [mul_assoc (offNorm Ch)]
        refine mul_le_mul_of_nonneg_left ?_ (offNorm_nonneg _)
        calc offNorm (flowMat D τ)ᵀ ≤ 1*Φ := by rw [one_mul]; exact oFT
          _ ≤ max Cd 1*Φ := mul_le_mul_of_nonneg_right (le_max_right _ _) hΦ
      have := mul_le_mul_of_nonneg_right o1 (mul_nonneg hP (mul_nonneg hA hbrk))
      exact le_of_eq_of_le (by ring) (this.trans_eq (by ring))
  have hbrk := brk_nonneg n (le_refl (0:ℝ))
  have hR := mul_le_mul hh key (norm_nonneg _) (by positivity)
  refine hR.trans ?_
  have hc : offNorm Ch*max Cd 1*Φ*offNorm Chᵀ ≤ Cc*max Cd 1*Φ*Cc := by
    have h1 : offNorm Ch*max Cd 1*Φ ≤ Cc*max Cd 1*Φ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right oCh (by positivity)) hΦ
    exact mul_le_mul h1 oChT (offNorm_nonneg _) (by positivity)
  have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc (mul_nonneg hP (mul_nonneg hA hbrk)))
    (mul_nonneg hP (norm_nonneg h))
  refine le_of_eq_of_le ?_ (this.trans (le_of_eq ?_))
  · ring
  · ring

end

end SlabHeat3D
