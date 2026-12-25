import SlabHeat3D.M4SelWindow
import SlabHeat3D.M4ReadCut

/-!
# M4: the selected drift through zero-time two-leg readings

growing.tex, proof of le:gr-identities: away from the newest rise, the selected drift is paid by
the two-leg readings. `⟨h,𝖣_{s₀s₁}(C^T)_qK⟩` is bounded by the reading of `h` (`pair_h_read`)
times the zero-time reading of `K` with the momentum row on the drifted leg
(`drift_epr`, `readML_negcol`). So (`sel_read`)
`|⟨h,𝖯K⟩|≤2C(j,2)·P‖h‖β` when every zero-time reading of `K` is at most `β`.

The sources of a rise level other than the newest rise are the propagated part and the
insertions; `sel_far_ins` bounds their selected drift by `2C(j,2)P‖h‖(A·brk(nT)+P∫‖g‖)`.
-/

namespace SlabHeat3D
open Matrix Finset Function FiniteMin Tensor
open scoped BigOperators Matrix InnerProductSpace
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
variable {ν ε : ℝ} (hν : 0<ν) (hε : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one hε hs
local notation "D" => energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs)

theorem pair_inj {j : ℕ} (s : LegPair j) : Injective (![legOfPair s 0,legOfPair s 1] : Fin 2 → Fin j) := by
  intro a b e
  have := legOfPair_ne s
  fin_cases a <;> fin_cases b <;> simp_all [eq_comm]

/-- **One pair and drift leg through the zero-time readings.** -/
theorem sel_pair_read {j : ℕ} (s : LegPair j) (k : Fin 2) (K h : Ten J j) {β : ℝ}
    (hK : ∀ (s2 : Fin 2 → Fin j) (hs2 : Injective s2) (p : Fin 2 → Bool),
      ‖readML s2 hs2 (rdCol hν hε hs (fun _ => 0) p (fun _ i => some i)) K‖ ≤ β) :
    |⟪h, pairD (fun i => energyPositionRow U⁻¹ i) (legOfPair s 0) (legOfPair s 1)
        (legOp (D)ᵀ (legOfPair s k) K)⟫_ℝ| ≤ physRowConst ν*‖h‖*β := by
  set s2 : Fin 2 → Fin j := ![legOfPair s 0,legOfPair s 1]
  have hs2 : Injective s2 := pair_inj s
  set a : I → J → ℝ := fun i => energyPositionRow U⁻¹ i
  have hq : legOfPair s k=s2 k := by fin_cases k <;> rfl
  have hpair : |⟪h, pairD a (s2 0) (s2 1) (legOp (D)ᵀ (s2 k) K)⟫_ℝ| ≤
      ‖readML s2 hs2 (fun _ => a) h‖*‖readML s2 hs2 (fun _ => a) (legOp (D)ᵀ (s2 k) K)‖ := by
    rw [real_inner_comm]
    have := pairD_read_cs s2 hs2 (Sum.inl (Classical.arbitrary I)) a (legOp (D)ᵀ (s2 k) K) h
    rwa [mul_comm] at this
  rw [hq]
  refine hpair.trans ?_
  have hh := pair_h_read hν hε hs s2 hs2 h
  rw [readML_legOp,transpose_transpose]
  set C : Fin 2 → I → J → ℝ := fun k' i => offCol U (decide (k'=k)) (fun i => some i) i
  have ec : (setColM (fun _ => a) k fun i => D *ᵥ a i)=setColM C k (fun i => -C k i) := by
    funext k' i
    by_cases hk : k'=k
    · subst hk; simp [setColM,C,a,drift_epr hν hε hs]
    · simp [setColM,hk,C,a,epr_offCol hν hε hs]
  rw [ec,readML_negcol]
  have eC : C=rdCol hν hε hs (fun _ => 0) (fun k' => decide (k'=k)) (fun _ i => some i) := by
    funext k' i; simp only [C,rdCol,mflow_zero]
  rw [eC]
  have key := hK s2 hs2 (fun k' => decide (k'=k))
  have hβ : 0 ≤ β := (norm_nonneg _).trans key
  have hP := physRowConst_nonneg ν
  exact (mul_le_mul hh key (norm_nonneg _) (by positivity)).trans (le_of_eq (by ring))

/-- **The selected drift through the zero-time readings.** -/
theorem sel_read {j : ℕ} (K h : Ten J (j+1)) {β : ℝ}
    (hK : ∀ (s2 : Fin 2 → Fin (j+1)) (hs2 : Injective s2) (p : Fin 2 → Bool),
      ‖readML s2 hs2 (rdCol hν hε hs (fun _ => 0) p (fun _ i => some i)) K‖ ≤ β) :
    |⟪h, selR U U⁻¹ K⟫_ℝ| ≤ (2*((j+1).choose 2:ℕ))*(physRowConst ν*‖h‖*β) := by
  simp only [selR,ContinuousLinearMap.coe_sum',ContinuousLinearMap.coe_comp',Finset.sum_apply,
    Function.comp_apply,map_sum,inner_sum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h1 : ∀ s : LegPair (j+1),|∑ q ∈ s.val,⟪h, pairD (fun i => energyPositionRow U⁻¹ i) (legOfPair s 0)
      (legOfPair s 1) (legOp (D)ᵀ q K)⟫_ℝ| ≤ 2*(physRowConst ν*‖h‖*β) := by
    intro s
    have hr := Finset.range_orderEmbOfFin s.val (leg_pair_card s)
    have es : s.val={legOfPair s 0,legOfPair s 1} := by
      ext q; constructor
      · intro hq; rcases mem_pair_val s hq with e | e <;> simp [e]
      · intro hq
        simp only [mem_insert,mem_singleton] at hq
        rcases hq with e | e <;> rw [e] <;> exact Finset.orderEmbOfFin_mem _ _ _
    rw [es,sum_pair (legOfPair_ne s)]
    refine (abs_add_le _ _).trans ?_
    have := sel_pair_read hν hε hs s 0 K h hK
    have := sel_pair_read hν hε hs s 1 K h hK
    linarith
  refine (sum_le_sum fun s _ => h1 s).trans (le_of_eq ?_)
  rw [sum_const,card_univ,card_legPair,nsmul_eq_mul]
  ring

/-- **The selected drift of a level, apart from the window of one source.** With `F=f+g`, the
part of `duh(n𝖢-s,F)(r)` other than the window of `f` is the propagated `e^{T(n𝖢-s)}duh(F)(r-T)`
(two-leg constant `A` at `r-T`, read after the time `nT`) and the window of `g`. -/
theorem sel_far_ins (hn : 0<n) {j : ℕ} {s0 : ℝ} (hs0 : 0 ≤ s0) {f g : ℝ → Ten J (j+1)}
    (hf : Continuous f) (hg : Continuous g) {r T Th A : ℝ} (hT : 0 ≤ T) (hTh : n*T ≤ Th)
    (htw : TwoRd hν hε hs (duh (levGen hν hε hs (j+1) n s0) (fun u => f u+g u) (r-T)) Th A)
    (h : Ten J (j+1)) :
    |⟪h, selR U U⁻¹ (duh (levGen hν hε hs (j+1) n s0) (fun u => f u+g u) r)⟫_ℝ-
      ⟪h, selR U U⁻¹ (∫ u in (r-T)..r,NormedSpace.exp ((r-u) • levGen hν hε hs (j+1) n s0) (f u))⟫_ℝ| ≤
      (2*((j+1).choose 2:ℕ))*(physRowConst ν*‖h‖*(A*brk n (n*T)+physRowConst ν*∫ u in (r-T)..r,‖g u‖)) := by
  set B := levGen (n:=n) (M:=M) hν hε hs (j+1) n s0
  have hB : ∀ v,⟪B v,v⟫_ℝ ≤ 0 := fun v => by
    have := levGen_dis hν hε hs hn (j+1) (Nat.cast_nonneg n) s0 v
    rw [real_inner_comm]
    exact this.trans (by nlinarith [sq_nonneg ‖v‖])
  have cF : Continuous fun u => f u+g u := hf.add hg
  set Y := NormedSpace.exp (T • B) (duh B (fun u => f u+g u) (r-T))
  set Gw := ∫ u in (r-T)..r,NormedSpace.exp ((r-u) • B) (g u)
  set Fw := ∫ u in (r-T)..r,NormedSpace.exp ((r-u) • B) (f u)
  have ce : Continuous fun u : ℝ => NormedSpace.exp ((r-u) • B) := (exp_cont B).comp (continuous_const.sub continuous_id)
  have hsplit : duh B (fun u => f u+g u) r=Fw+(Y+Gw) := by
    rw [duh_split B cF r T]
    simp only [map_add]
    rw [intervalIntegral.integral_add ((ce.clm_apply hf).intervalIntegrable _ _) ((ce.clm_apply hg).intervalIntegrable _ _)]
    abel
  rw [hsplit,map_add,inner_add_right,add_sub_cancel_left]
  refine sel_read hν hε hs (Y+Gw) h fun s2 hs2 p => ?_
  set R := readML s2 hs2 (rdCol (n:=n) (M:=M) hν hε hs (fun _ => 0) p (fun _ i => some i))
  rw [map_add]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · have ey : Y=Real.exp (-(s0*T)) • NormedSpace.exp ((T*n) • cSum (j:=j+1) (D)ᵀ) (duh B (fun u => f u+g u) (r-T)) := by
      simp only [Y,B,levGen]
      rw [exp_level_split]; rfl
    rw [ey,map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    have h1 : Real.exp (-(s0*T)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    have h2 := exp_read_shift hν hε hs s2 hs2 (t:=T*n) (by positivity) (fun _ => 0) p (fun _ i => some i)
      (Sum.inl ⟨0,0,0⟩) (duh B (fun u => f u+g u) (r-T))
    have h3 := htw s2 hs2 (n*T) (fun _ => T*n+0) (by positivity) (fun _ => by simp [mul_comm])
      (fun _ => by simpa [mul_comm] using hTh) p (fun _ i => some i) (fun _ => optInj_some (n:=n) (M:=M))
    have h4 : 0 ≤ ‖R (NormedSpace.exp ((T*n) • cSum (j:=j+1) (D)ᵀ) (duh B (fun u => f u+g u) (r-T)))‖ := norm_nonneg _
    calc Real.exp (-(s0*T))*‖R (NormedSpace.exp ((T*n) • cSum (j:=j+1) (D)ᵀ) (duh B (fun u => f u+g u) (r-T)))‖
        ≤ 1*‖R (NormedSpace.exp ((T*n) • cSum (j:=j+1) (D)ᵀ) (duh B (fun u => f u+g u) (r-T)))‖ :=
          mul_le_mul_of_nonneg_right h1 h4
      _ ≤ A*brk n (n*T) := by rw [one_mul]; exact h2.trans h3
  · exact (read0_le hν hε hs s2 hs2 p _ (fun _ => optInj_some (n:=n) (M:=M)) _).trans
      (mul_le_mul_of_nonneg_left (window_le B hB hg hT) (physRowConst_nonneg ν))

end

end SlabHeat3D
