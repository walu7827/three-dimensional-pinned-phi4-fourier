import SlabHeat3D.M4NewestT
import SlabHeat3D.M4RecNorm
import SlabHeat3D.M4GrLayer

/-!
# M4: near-invariance, quantitative (le:near-inv, le:gr-identities)

dressed.tex, le:near-inv: "`0≤I-U_h^*U_h≤I-(U^{⊗j})^*U^{⊗j}≤I` and the middle form vanishes
on `V_l`, so `(I-U_h^*U_h)V_l=o(1)`; apply `U_h^*` to `U^{⊗j}V_l=V_l+o(1)`". growing.tex,
le:gr-identities, uses it quantitatively: "the other legs' propagation is replaced at cost
`(1+t)n^{-1/4}` times a coarse factor". Abstractly, for contractions `W=U_hV` (`near_inv`):
`‖VZ-U_h^*Z‖≤√(2‖Z‖‖WZ-Z‖)+‖WZ-Z‖`, and `‖e^{tC}Z-Z‖≤t‖CZ‖` for a dissipative `C`
(`exp_sub_le`).
-/

namespace SlabHeat3D
open scoped InnerProductSpace

section abstract
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

theorem sub_adj_sq (Uh : V →L[ℝ] V) (hU : ‖Uh‖ ≤ 1) (y : V) :
    ‖y-ContinuousLinearMap.adjoint Uh (Uh y)‖^2 ≤ ‖y‖^2-‖Uh y‖^2 := by
  set w := ContinuousLinearMap.adjoint Uh (Uh y)
  have h1 : ⟪y,w⟫_ℝ=‖Uh y‖^2 := by
    rw [ContinuousLinearMap.adjoint_inner_right,real_inner_self_eq_norm_sq]
  have h2 : ‖w‖ ≤ ‖Uh y‖ := by
    calc ‖w‖ ≤ ‖ContinuousLinearMap.adjoint Uh‖*‖Uh y‖ := (ContinuousLinearMap.adjoint Uh).le_opNorm _
      _ ≤ 1*‖Uh y‖ := by
        gcongr; rw [LinearIsometryEquiv.norm_map]; exact hU
      _=‖Uh y‖ := one_mul _
  rw [@norm_sub_sq_real,h1]
  nlinarith [norm_nonneg w,norm_nonneg (Uh y)]

/-- **Near-invariance**: for contractions with `W=U_hV`. -/
theorem near_inv (Uh Vo W : V →L[ℝ] V) (hU : ‖Uh‖ ≤ 1) (hV : ‖Vo‖ ≤ 1) (hW : W=Uh*Vo) (Z : V) :
    ‖Vo Z-ContinuousLinearMap.adjoint Uh Z‖ ≤ Real.sqrt (2*‖Z‖*‖W Z-Z‖)+‖W Z-Z‖ := by
  set y := Vo Z
  have hWZ : W Z=Uh y := by rw [hW]; rfl
  have e : y-ContinuousLinearMap.adjoint Uh Z=(y-ContinuousLinearMap.adjoint Uh (Uh y))+
      ContinuousLinearMap.adjoint Uh (W Z-Z) := by
    rw [map_sub,hWZ]; abel
  have hy : ‖y‖ ≤ ‖Z‖ := (Vo.le_opNorm Z).trans (by nlinarith [norm_nonneg Z])
  have hadj : ‖ContinuousLinearMap.adjoint Uh (W Z-Z)‖ ≤ ‖W Z-Z‖ :=
    ((ContinuousLinearMap.adjoint Uh).le_opNorm _).trans
      (by rw [LinearIsometryEquiv.norm_map]; nlinarith [norm_nonneg (W Z-Z)])
  have hfirst : ‖y-ContinuousLinearMap.adjoint Uh (Uh y)‖ ≤ Real.sqrt (2*‖Z‖*‖W Z-Z‖) := by
    apply Real.le_sqrt_of_sq_le
    have s := sub_adj_sq Uh hU y
    have hn : ‖W Z‖=‖Uh y‖ := by rw [hWZ]
    rw [← hn] at s
    have t1 : ‖Z‖-‖W Z‖ ≤ ‖W Z-Z‖ := by
      have := norm_sub_norm_le Z (W Z); rw [norm_sub_rev] at this; exact this
    have t2 : ‖W Z‖ ≤ ‖Z‖ := by rw [hWZ]; exact (Uh.le_opNorm y).trans (by nlinarith [norm_nonneg y])
    have hy2 : ‖y‖^2 ≤ ‖Z‖^2 := pow_le_pow_left₀ (norm_nonneg _) hy 2
    nlinarith [norm_nonneg (W Z),norm_nonneg Z,norm_nonneg (W Z-Z),
      mul_le_mul_of_nonneg_right t1 (add_nonneg (norm_nonneg Z) (norm_nonneg (W Z)))]
  rw [e]
  exact (norm_add_le _ _).trans (add_le_add hfirst hadj)

/-- **`‖e^{tC}Z-Z‖≤t‖CZ‖`** for a dissipative `C`. -/
theorem exp_sub_le (C : V →L[ℝ] V) (hC : ∀ v,⟪C v,v⟫_ℝ ≤ 0) (Z : V) {t : ℝ} (ht : 0 ≤ t) :
    ‖NormedSpace.exp (t • C) Z-Z‖ ≤ t*‖C Z‖ := by
  have hd : ∀ s,HasDerivAt (fun s : ℝ => NormedSpace.exp (s • C) Z) (NormedSpace.exp (s • C) (C Z)) s := by
    intro s
    have h := hasDerivAt_exp_smul_const (𝕂:=ℝ) C s
    have := (ContinuousLinearMap.apply ℝ V Z).hasFDerivAt.comp_hasDerivAt s h
    convert this using 1
  have hb : ∀ s ∈ Set.Ico (0:ℝ) t,‖NormedSpace.exp (s • C) (C Z)‖ ≤ ‖C Z‖ :=
    fun s hs => FiniteMin.exp_contr C hC _ hs.1
  have := norm_image_sub_le_of_norm_deriv_le_segment' (f:=fun s : ℝ => NormedSpace.exp (s • C) Z)
    (fun s _ => (hd s).hasDerivWithinAt) hb t (Set.right_mem_Icc.2 ht)
  simpa [NormedSpace.exp_zero,mul_comm] using this

end abstract
section slab
variable {n M : ℕ} [NeZero M]
open Finset Matrix Tensor Function

/-- One leg of `𝖢` is dissipative: `⟨(C^T)_lZ,Z⟩=-‖(Γ_p)_lZ‖²≤0`. -/
theorem leg_dis (hn : 0<n) {U : Matrix (Site n M) (Site n M) ℝ} (hu : Uᵀ=U) {j : ℕ} (l : Fin j)
    (Z : Ten (SlabCoord (Site n M)) j) : ⟪legOp (energyDriftMatrix U)ᵀ l Z,Z⟫_ℝ ≤ 0 := by
  have h1 : ⟪legOp (energyDriftMatrix U)ᵀ l Z,Z⟫_ℝ=⟪legOp (energyDriftMatrix U) l Z,Z⟫_ℝ := by
    rw [inner_legOp,real_inner_comm,transpose_transpose]
  have h2 : ⟪legOp ((energyDriftMatrix U)ᵀ+energyDriftMatrix U) l Z,Z⟫_ℝ=
      (-2:ℝ)*⟪legOp faceGamma l Z,Z⟫_ℝ := by
    rw [drift_add_transpose hu,legOp_smul,ContinuousLinearMap.smul_apply,real_inner_smul_left]
  rw [legOp_add,ContinuousLinearMap.add_apply,inner_add_left,h1] at h2
  have h3 := inner_faceGamma (M:=M) hn l Z
  nlinarith [sq_nonneg ‖legOp (faceGamma (n:=n) (M:=M)) l Z‖]

theorem legs_dis (hn : 0<n) {U : Matrix (Site n M) (Site n M) ℝ} (hu : Uᵀ=U) {j : ℕ} (S : Finset (Fin j))
    (Z : Ten (SlabCoord (Site n M)) j) : ⟪(∑ r ∈ S,legOp (energyDriftMatrix U)ᵀ r) Z,Z⟫_ℝ ≤ 0 := by
  rw [ContinuousLinearMap.sum_apply,sum_inner]
  exact sum_nonpos fun r _ => leg_dis hn hu r Z

theorem opNorm_exp_le (hn : 0<n) {U : Matrix (Site n M) (Site n M) ℝ} (hu : Uᵀ=U) {j : ℕ}
    (S : Finset (Fin j)) {τ : ℝ} (hτ : 0 ≤ τ) :
    ‖NormedSpace.exp (τ • ∑ r ∈ S,legOp (energyDriftMatrix U)ᵀ r)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun Z => by
    rw [one_mul]; exact FiniteMin.exp_contr _ (legs_dis hn hu S) Z hτ

/-- **Near-invariance on the slab**: `‖∏_{r≠h}U_r(τ)Z-U_h(τ)^*Z‖≤√(2τ‖Z‖‖𝖢Z‖)+τ‖𝖢Z‖`. -/
theorem slab_near_inv (hn : 0<n) {U : Matrix (Site n M) (Site n M) ℝ} (hu : Uᵀ=U) {j : ℕ} (h : Fin j)
    {τ : ℝ} (hτ : 0 ≤ τ) (Z : Ten (SlabCoord (Site n M)) j) :
    ‖NormedSpace.exp (τ • ∑ r ∈ univ.erase h,legOp (energyDriftMatrix U)ᵀ r) Z-
        ContinuousLinearMap.adjoint (legOp (FiniteMin.flowMat (energyDriftMatrix U)ᵀ τ) h) Z‖ ≤
      Real.sqrt (2*‖Z‖*(τ*‖cSum (energyDriftMatrix U)ᵀ Z‖))+τ*‖cSum (energyDriftMatrix U)ᵀ Z‖ := by
  set D := (energyDriftMatrix U)ᵀ
  have eh : NormedSpace.exp (τ • legOp D h)=legOp (FiniteMin.flowMat D τ) h := exp_legOp D h τ
  have hU : ‖legOp (FiniteMin.flowMat D τ) h‖ ≤ 1 := by
    rw [← eh]
    have := opNorm_exp_le hn hu {h} hτ
    simpa using this
  have c0 : Commute (legOp D h) (∑ r ∈ univ.erase h,legOp D r) :=
    Commute.sum_right _ _ _ fun r hr => legOp_commute D D (fun e => (ne_of_mem_erase hr) e.symm)
  have c1 : Commute (τ • legOp D h) (τ • ∑ r ∈ univ.erase h,legOp D r) :=
    commute_smul_right (commute_smul_left c0 τ) τ
  have rad := NormedSpace.expSeries_radius_eq_top ℝ (Ten (SlabCoord (Site n M)) j →L[ℝ] Ten (SlabCoord (Site n M)) j)
  have hW : NormedSpace.exp (τ • cSum (j:=j) D)=legOp (FiniteMin.flowMat D τ) h *
      NormedSpace.exp (τ • ∑ r ∈ univ.erase h,legOp D r) := by
    have hs : τ • cSum (j:=j) D=τ • legOp D h+τ • ∑ r ∈ univ.erase h,legOp D r := by
      unfold cSum; rw [← add_sum_erase _ _ (mem_univ h),smul_add]
    rw [hs,← eh,NormedSpace.exp_add_of_commute_of_mem_ball (𝕂:=ℝ) c1
      (by rw [rad]; exact Metric.mem_eball.2 (edist_lt_top _ _)) (by rw [rad]; exact Metric.mem_eball.2 (edist_lt_top _ _))]
  have key := near_inv _ _ _ hU (opNorm_exp_le hn hu _ hτ) hW Z
  have hdC : ∀ v,⟪cSum (j:=j) D v,v⟫_ℝ ≤ 0 := fun v => by
    have := legs_dis hn hu univ v; simpa [cSum] using this
  have hs := exp_sub_le (cSum (j:=j) D) hdC Z hτ
  refine key.trans (add_le_add (Real.sqrt_le_sqrt ?_) hs)
  exact mul_le_mul_of_nonneg_left hs (by positivity)

/-- `K` on leg `h`, `U(τ)` on the others. -/
theorem genFlow_leg (D K : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) {j : ℕ} (h : Fin j) (τ : ℝ)
    (X : Ten (SlabCoord (Site n M)) j) :
    WithLp.toLp 2 (genFlow (update (fun _ => FiniteMin.flowMat D τ) h K) X.ofLp)=
      legOp K h (NormedSpace.exp (τ • ∑ r ∈ univ.erase h,legOp D r) X) := by
  have e1 : NormedSpace.exp (τ • ∑ r ∈ univ.erase h,legOp D r) X=WithLp.toLp 2
      (genFlow (fun k => if k ∈ univ.erase h then FiniteMin.flowMat D τ else 1) X.ofLp) := by
    rw [← exp_legs D τ (univ.erase h) X]
  rw [e1]
  apply WithLp.ofLp_injective
  rw [legOp_genFlow]
  change genFlow (update (fun _ => FiniteMin.flowMat D τ) h K) X.ofLp=_
  congr 1
  funext k
  by_cases hk : k=h
  · subst hk; simp
  · rw [update_of_ne hk,update_of_ne hk]; simp [hk]

/-- **`𝖳(τ)` against `∑_h(KU(τ)^*)_h`** on the slab. -/
theorem tOp_near (hn : 0<n) {U : Matrix (Site n M) (Site n M) ℝ} (hu : Uᵀ=U) {j : ℕ}
    (K : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) {κ : ℝ} (hκ : 0 ≤ κ)
    (hK : ∀ v : SlabCoord (Site n M) → ℝ,∑ c,(∑ s,K c s*v s)^2 ≤ κ^2*∑ c,v c^2)
    {τ : ℝ} (hτ : 0 ≤ τ) (Z : Ten (SlabCoord (Site n M)) j) :
    ‖WithLp.toLp 2 (tOp K (FiniteMin.flowMat (energyDriftMatrix U)ᵀ τ) Z.ofLp)-
        ∑ h,legOp (K*(FiniteMin.flowMat (energyDriftMatrix U)ᵀ τ)ᵀ) h Z‖ ≤
      j*(κ*(Real.sqrt (2*‖Z‖*(τ*‖cSum (energyDriftMatrix U)ᵀ Z‖))+τ*‖cSum (energyDriftMatrix U)ᵀ Z‖)) := by
  set D := (energyDriftMatrix U)ᵀ
  set Φ := FiniteMin.flowMat D τ
  have e : WithLp.toLp 2 (tOp K Φ Z.ofLp)=∑ h,WithLp.toLp 2 (genFlow (update (fun _ => Φ) h K) Z.ofLp) := by
    apply WithLp.ofLp_injective; funext t; simp [tOp]
  rw [e,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have : ∀ h ∈ (univ : Finset (Fin j)),‖WithLp.toLp 2 (genFlow (update (fun _ => Φ) h K) Z.ofLp)-
      legOp (K*Φᵀ) h Z‖ ≤ κ*(Real.sqrt (2*‖Z‖*(τ*‖cSum D Z‖))+τ*‖cSum D Z‖) := by
    intro h _
    rw [genFlow_leg,← legOp_mul,ContinuousLinearMap.comp_apply,← map_sub,← legOp_adjoint]
    exact (norm_legOp_le K h hκ hK _).trans (mul_le_mul_of_nonneg_left (slab_near_inv hn hu h hτ Z) hκ)
  refine (sum_le_sum this).trans ?_
  simp

end slab

end SlabHeat3D
