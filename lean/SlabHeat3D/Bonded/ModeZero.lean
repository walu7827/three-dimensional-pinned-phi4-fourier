import SlabHeat3D.Bonded.ModeEps
import SlabHeat3D.StSymbolV0

/-! # M3, Lemma st-symbol: the zeroth-order term `V^{(0)}`

Paper (proof of Lemma st-symbol): "At zero quartic coefficient Gaussian
pairing gives `N_3H=3 diag(μq_i²)`, whose column symbol is constant, and
the end bound on the first derivative gives the claim with the stated
`V^{(0)}`."

At `ε=0` the second Ward identity `N₃K=3D-εT` reads `N₃H=3diag(K^{-1}_{ii})`
(this is the Gaussian pairing). Its real block in every mode is
`3·diag(slab site variance)`, its column kernel is `3·(column site
variance)·δ_0` (the slab site variance at the centre of a long column
converges to the column one by `reflMat_end`), and the reflected
periodization of a `δ` kernel is a multiple of the identity. Hence
`V_k(0)=diag(V^{(0)})` with `V^{(0)}=endPotential0`, whose properties
(nonnegative, end-bounded, `V^{(0)}_{00}≥3/121`) are in `StSymbolV0`.
As there, `ν=g=1`.
-/

namespace SlabHeat3D.Bonded
open Finset Matrix Filter Topology
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {M : ℕ} [NeZero M]

theorem hsm_zero : (0:ℝ)*n3W 1 1≤1/2 := by simp

/-- **Gaussian pairing**: `N₃H=3 diag(K^{-1}_{ii})` at `ε=0`. -/
theorem n3Stiff_zero (n : ℕ) : n3Stiff n M 1 1 0=
    Matrix.diagonal fun i => 3*(SlabHeat3D.hartreeMatrix 1 1 0 (0 : Field n M))⁻¹ i i := by
  unfold n3Stiff
  rw [stiff_zero one_pos zero_le_one,n3_ward one_pos zero_le_one le_rfl,zero_smul,sub_zero]
  unfold varDiag
  rw [cov_zero one_pos zero_le_one]
  ext i j
  by_cases h : i=j
  · subst h; simp
  · simp [Matrix.diagonal_apply_ne _ h]

theorem realBlock_diagonal {n : ℕ} (d : Site n M → ℝ) (k : Face M) :
    realBlock (Matrix.diagonal d) k=Matrix.diagonal fun l => d (l,0) := by
  ext l j
  unfold realBlock modeBlock
  by_cases h : l=j
  · subst h
    rw [sum_eq_single (0 : Face M)]
    · simp [modeChar_zero]
    · intro y _ hy
      rw [Matrix.diagonal_apply_ne _ (by simp [Prod.ext_iff,Ne.symm hy])]; simp
    · simp
  · rw [Matrix.diagonal_apply_ne _ h]
    refine (congrArg Complex.re (sum_eq_zero fun y _ => ?_)).trans (by simp)
    rw [Matrix.diagonal_apply_ne _ (by simp [Prod.ext_iff,h])]; simp

/-- The slab site variance at the centre of a long column converges to the
column site variance. -/
theorem centre_var_tendsto :
    Tendsto (fun c : ℕ => slabSiteVar (2*c) M (colSite c 0 (0 : Face M)).1) atTop (𝓝 (columnSiteVar M)) := by
  set K := 2*(2/3)*Real.exp (Real.log 2)*geomZ (Real.log 2)
  have l2 := Real.log_pos one_lt_two
  have gz : 0≤geomZ (Real.log 2) := tsum_nonneg fun _ => (Real.exp_pos _).le
  have K0 : 0≤K := by positivity
  have M0 : (0:ℝ)<(M:ℝ)^2 := by have := NeZero.ne M; positivity
  have bound (c : ℕ) : |slabSiteVar (2*c) M (colSite c 0 (0 : Face M)).1-columnSiteVar M|≤
      K*(2*Real.exp (-Real.log 2*c)) := by
    set l := (colSite c 0 (0 : Face M)).1
    have lv : ((l:ℕ):ℝ)=c := by
      have := colSite_val (m:=c) (z:=0) (by simp) (0 : Face M)
      have : (l:ℕ)=c := by simp only [zero_add] at this; exact_mod_cast this
      rw [this]
    have b (k : Face M) : |reflMat (colKernel (modeA k)) (2*c+1) l l-colKernel (modeA k) 0|≤
        K*(2*Real.exp (-Real.log 2*c)) := by
      have := reflMat_end (N:=2*c+1) l2 (by norm_num : (0:ℝ)≤2/3) (colKernel_uniform (modeA_range k).1) l l
      simp only [sub_self] at this
      refine this.trans (mul_le_mul_of_nonneg_left ?_ K0)
      rw [lv]; push_cast
      have c0 : (0:ℝ)≤c := Nat.cast_nonneg _
      rw [two_mul (Real.exp _)]
      exact add_le_add (Real.exp_le_exp.2 (by nlinarith)) (Real.exp_le_exp.2 (by nlinarith))
    rw [slabSiteVar_modes,columnSiteVar,← mul_sub,← sum_sub_distrib,abs_mul,abs_of_pos (by positivity)]
    refine (mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => b k))
      (by positivity)).trans (le_of_eq ?_)
    rw [sum_const,nsmul_eq_mul,card_univ]
    have c : (Fintype.card (Face M):ℝ)=(M:ℝ)^2 := by simp [ZMod.card]; ring
    have M1 : (M:ℝ)≠0 := by have := NeZero.ne M; exact_mod_cast this
    rw [c]; field_simp
  have lim : Tendsto (fun c : ℕ => K*(2*Real.exp (-Real.log 2*c))) atTop (𝓝 0) := by
    have e : Tendsto (fun c : ℕ => Real.exp (-Real.log 2*c)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (by linarith))
    simpa using (e.const_mul 2).const_mul K
  exact (tendsto_iff_norm_sub_tendsto_zero).2 (squeeze_zero (fun _ => norm_nonneg _) bound lim)

/-- **The column kernel at `ε=0`** is `3·(column site variance)·δ`. -/
theorem famLim_n3_zero (m : ℤ) (y : Face M) :
    famLim (n3StiffFam M 1 1 0) m 0 0 y=if m=0 ∧ y=0 then 3*columnSiteVar M else 0 := by
  have a0 := slab_decay_pos (ν:=1) (g:=1) one_pos zero_le_one
  have t := fam_tendsto (n3StiffFam_comparable (M:=M) one_pos zero_le_one le_rfl hsm_zero)
    (productConst_nonneg one_pos zero_le_one) (by positivity) (by positivity) m 0 0 y
  refine tendsto_nhds_unique t ?_
  have val (c : ℕ) : famCol (n3StiffFam M 1 1 0) c m 0 0 y=
      if colSite c m (0 : Face M)=colSite c 0 y then
        3*slabSiteVar (2*c) M (colSite c m (0 : Face M)).1 else 0 := by
    simp only [famCol,n3StiffFam,n3Stiff_zero,Matrix.diagonal_apply]
    split_ifs with h
    · rfl
    · rfl
  simp_rw [val]
  split_ifs with h
  · obtain ⟨rfl,rfl⟩ := h
    simpa using centre_var_tendsto.const_mul 3
  · refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨m.natAbs,fun c hc => ?_⟩)
    beta_reduce
    rw [if_neg]
    intro e
    have e1 := congrArg (fun s : Site (2*c) M => ((s.1.val : ℕ) : ℤ)) e
    have e2 := congrArg Prod.snd e
    simp only at e1 e2
    rw [colSite_val hc,colSite_val (by simp)] at e1
    exact h ⟨by omega,by simpa [colSite] using e2.symm⟩

theorem modeKernel_zero (k : Face M) (m : ℤ) :
    modeKernel M 1 1 0 k m=if m=0 then 3*columnSiteVar M else 0 := by
  unfold modeKernel
  simp_rw [famLim_n3_zero]
  split_ifs with h
  · rw [sum_eq_single (0 : Face M)]
    · simp [h,modeChar_zero]
    · intro y _ hy; simp [hy]
    · simp
  · simp [h]

theorem reflMat_delta (v : ℝ) (N : ℕ) [NeZero N] :
    reflMat (fun m : ℤ => if m=0 then v else 0) N=v • (1 : Matrix (Fin N) (Fin N) ℝ) := by
  ext i j
  have hi := i.isLt; have hj := j.isLt
  simp only [reflMat,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul]
  rw [tsum_eq_single 0]
  · simp only [mul_zero,add_zero]
    have h2 : ¬ ((i:ℤ)+j+1=0) := by omega
    rw [if_neg h2,add_zero]
    by_cases h : i=j
    · subst h; simp
    · have : ¬ ((i:ℤ)-j=0) := fun e => h (Fin.ext (by omega))
      simp [this,h]
  · intro m hm
    have a1 : ¬ ((i:ℤ)-j+2*N*m=0) := by
      intro e
      rcases lt_or_gt_of_ne hm with h|h <;> nlinarith
    have a2 : ¬ ((i:ℤ)+j+1+2*N*m=0) := by
      intro e
      rcases lt_or_gt_of_ne hm with h|h <;> nlinarith
    simp [a1,a2]

/-- **`V_k(0)=diag(V^{(0)})`** in every mode. -/
theorem modeV_zero (n : ℕ) (k : Face M) :
    modeV n M 1 1 0 k=Matrix.diagonal (endPotential0 n M) := by
  unfold modeV
  rw [← reflMat_modeSymbol one_pos zero_le_one le_rfl hsm_zero k,n3Stiff_zero,realBlock_diagonal]
  have e : modeKernel M 1 1 0 k=fun m => if m=0 then 3*columnSiteVar M else 0 := funext (modeKernel_zero k)
  rw [e,reflMat_delta]
  ext l j
  by_cases h : l=j
  · subst h; simp [endPotential0,slabSiteVar]; ring
  · simp [Matrix.diagonal_apply_ne _ h,Matrix.one_apply_ne h]

/-- **Lemma st-symbol in each real mode** (`ν=g=1`): `H_k=a_k+P+εf_k(P)+εV_k`
with `V_k=V^{(0)}+O_end(ε)`, `V^{(0)}` the diagonal of
`3((K^{-1}_{slab})_{ii}-(K^{-1}_∞)_{00})`, uniformly in the slab, the
period, the mode and `0≤ε≤1` small. -/
theorem stiffness_mode_V0 : ∃ C,0≤C ∧ ∀ {ε : ℝ},ε ∈ Set.Icc (0:ℝ) 1 → ε*n3W 1 1≤1/2 →
    ∀ (n : ℕ) (k : Face M),
      realBlock (exactStiffness n M 1 1 ε) k=
          modeA k • (1 : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)+pathMatrix (n+1)+
            ε • cfc (modeSymbol M 1 1 ε k) (pathMatrix (n+1))+
            ε • (Matrix.diagonal (endPotential0 n M)+(modeV n M 1 1 ε k-modeV n M 1 1 0 k)) ∧
        ∀ l j : Fin (n+1),|(modeV n M 1 1 ε k-modeV n M 1 1 0 k) l j|≤
          ε*C*endForm (slabDecayRate 1 1/3072) n l j := by
  obtain ⟨C,C0,h⟩ := modeV_lip (M:=M) one_pos zero_le_one
  refine ⟨C,C0,fun {ε} he hsm n k => ⟨?_,fun l j => h he hsm n k l j⟩⟩
  rw [(stiffness_mode_symbol one_pos zero_le_one he.1 hsm k).1,modeMat_one,modeV_zero]
  abel

end
end SlabHeat3D.Bonded
