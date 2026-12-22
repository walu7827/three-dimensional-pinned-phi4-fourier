import SlabHeat3D.StableContra
import SlabHeat3D.StableInverse
import SlabHeat3D.TransitSourceCost
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # M3: the end of the proof of (stable)

Paper (technical.tex, proof of (stable)): "Finite dimensionality gives the
inverse bound. Taking the energy of `K_e^*u=f` now gives
`‖X(K_e^*)^{-1}f‖≤C_ℓ‖f‖`. Testing against `h` proves the second bound of
(stable)."

* `stable_lower`: the contradiction argument. If `K_e^*` had unit vectors
  `u` with `K_e^*u=o(1)` along a subsequence, the normalized exact
  coefficients would satisfy all hypotheses of `stable_contra`
  (`exact_unit`, `exact_pre`, `exact_ret`, `exact_eq`, `exact_chain`, the
  window data of `stable_window_par` with `θ_*=1/2`). Hence `‖K_e^*u‖≥c‖u‖`
  for all large indices.
* `source_inv_sq`: the energy of `K_e^*u=g` with `u=(K_e^*)^{-1}g`, and the
  test against `h` (`physical_transit_source_cost`, `B=X^*h`, `‖h‖²=1/2`).
  The return term `nε²⟨u,O₂D_nO₂^{-1}u⟩` is bounded by `‖Ψ‖≤Q`
  (`psiMap_bound`) and the Gram lower bound `‖y‖≤2‖Φy‖` (`phiMap_lower`,
  the Gram comparison `M_G=I+O(ε)` of the paper).
* `stable_estimate`: `StableEstimate ℓ` for every `ℓ>0`.
-/

namespace SlabHeat3D.EulerSum
open Filter Topology Matrix Finset Real MeasureTheory
open scoped InnerProductSpace Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-! ### The window projection `E` -/

section win
variable {n M : ℕ} [NeZero M]

/-- The window projection has opposite-polarization range. -/
theorem opp_winE (φ : Face M → Fin (n+1) → Fin (n+1) → ℝ) (θ : Face M → Fin (n+1) → ℝ) (θs : ℝ)
    (Y : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) :
    oppPart (winE φ θ θs Y)=winE φ θ θs Y := by
  ext i j
  rcases i with i|i <;> rcases j with j|j <;>
    simp [oppPart,winE,symPart,rotPart,toBlocks₁₁,toBlocks₁₂,toBlocks₂₁,toBlocks₂₂] <;> ring

theorem eMap_inner {φ : Face M → Fin (n+1) → Fin (n+1) → ℝ}
    (h : ∀ k j l,∑ i,φ k j i*φ k l i=if j=l then 1 else 0) (hφ : ∀ k,φ (-k)=φ k)
    {θ : Face M → Fin (n+1) → ℝ} (hθ : ∀ k,θ (-k)=θ k) (θs : ℝ) (x x' : QSpace n M) :
    ⟪eMap φ θ θs x,x'⟫_ℝ=⟪x,eMap φ θ θs x'⟫_ℝ := by
  rw [eu_inner_mat,eu_inner_mat]
  exact winE_symm h hφ hθ θs (toMat x) (toMat x')

theorem eMap_idem {φ : Face M → Fin (n+1) → Fin (n+1) → ℝ}
    (h : ∀ k j l,∑ i,φ k j i*φ k l i=if j=l then 1 else 0) (hφ : ∀ k,φ (-k)=φ k)
    {θ : Face M → Fin (n+1) → ℝ} (hθ : ∀ k,θ (-k)=θ k) (θs : ℝ) (x : QSpace n M) :
    eMap φ θ θs (eMap φ θ θs x)=eMap φ θ θs x :=
  toMat_inj (winE_idem h hφ hθ θs (toMat x))

theorem eMap_opp (φ : Face M → Fin (n+1) → Fin (n+1) → ℝ) (θ : Face M → Fin (n+1) → ℝ) (θs : ℝ)
    (x : QSpace n M) : oppPart (toMat (eMap φ θ θs x))=toMat (eMap φ θ θs x) :=
  opp_winE φ θ θs (toMat x)

end win

/-! ### The Gram lower bound for `Φ` -/

/-- **`‖y‖≤2‖Φy‖`** on symmetric coefficients, uniformly in `n,M` and small
`ε`: the degree-two Gram comparison `‖O₂C‖²≥(2-2εr)‖C‖²` and the chart
`𝓡=1+O(ε)`. -/
theorem phiMap_lower : ∃ ε1>0,∀ (n M : ℕ) [NeZero M] {ε : ℝ} (hε : 0≤ε) (hs : 3*ε<(1:ℝ)^4),ε ≤ ε1 →
    ∀ v : QSpace n M,(toMat v)ᵀ=toMat v → ‖v‖ ≤ 2*‖phiMap (n:=n) (M:=M) hε hs v‖ := by
  set K := Real.exp (2*gradeExponent 1 1*((2:ℕ)+1:ℝ)^4)
  have K0 : 0<K := Real.exp_pos _
  have n30 : 0 ≤ n3W 1 1 := by
    unfold n3W; have := slab_green_bound_pos (ν:=1) (g:=1) one_pos zero_le_one; positivity
  have s0 : 0 ≤ stiffW 1 1 := by unfold stiffW; positivity
  have D0 : 0 ≤ hexD := hexD_nonneg
  set w := 2*hexD*(3+2*stiffW 1 1)+1
  have w0 : 0<w := by positivity
  refine ⟨min (min (1/(2*n3W 1 1+1)) (1/(10*K))) (1/w),by positivity,fun n M _ ε hε hs hε1 v hv => ?_⟩
  have hsm : ε*n3W 1 1 ≤ 1/2 := by
    have : ε ≤ 1/(2*n3W 1 1+1) := hε1.trans ((min_le_left _ _).trans (min_le_left _ _))
    calc ε*n3W 1 1 ≤ 1/(2*n3W 1 1+1)*n3W 1 1 := mul_le_mul_of_nonneg_right this n30
      _ ≤ 1/2 := by rw [div_mul_eq_mul_div,one_mul,div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have small : ε*K ≤ 1/10 := by
    have : ε ≤ 1/(10*K) := hε1.trans ((min_le_left _ _).trans (min_le_right _ _))
    calc ε*K ≤ 1/(10*K)*K := mul_le_mul_of_nonneg_right this K0.le
      _ = 1/10 := by field_simp
  have hw : ε*w ≤ 1 := by
    have : ε ≤ 1/w := hε1.trans (min_le_right _ _)
    calc ε*w ≤ 1/w*w := mul_le_mul_of_nonneg_right this w0.le
      _ = 1 := by field_simp
  set C := toHartree hε hs (toMat v)
  have hC : Cᵀ=C := chart_conj_symm _ hv
  have g := o2_gram (n:=n) (M:=M) one_pos zero_le_one hε hs (Cexp:=2*gradeExponent 1 1) le_rfl small hC hC
  have e : ‖phiMap (n:=n) (M:=M) hε hs v‖^2=∫ x,physicalO2 one_pos zero_le_one hε hs C x*
      physicalO2 one_pos zero_le_one hε hs C x ∂gibbs n M 1 1 ε := by
    rw [← real_inner_self_eq_norm_sq]
    exact real_trial_inner one_pos zero_le_one hε (physicalO2_temperate one_pos zero_le_one hε hs C)
      (physicalO2_temperate one_pos zero_le_one hε hs C)
  have q0 : 0 ≤ quadraticCoeffSq C := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have hq : Real.sqrt (quadraticCoeffSq C)*Real.sqrt (quadraticCoeffSq C)=quadraticCoeffSq C :=
    Real.mul_self_sqrt q0
  have e2 : (∑ a,∑ b,C a b*C a b)=quadraticCoeffSq C := by
    simp only [quadraticCoeffSq,sq]
  rw [mul_assoc,hq,e2] at g
  have g' : quadraticCoeffSq C ≤ ‖phiMap (n:=n) (M:=M) hε hs v‖^2 := by
    rw [e]; have := (abs_le.mp g).1; nlinarith
  have qh : quadraticCoeffSq C=hsN C^2 := by rw [hsN_sq]; rfl
  have hCn : hsN C ≤ ‖phiMap (n:=n) (M:=M) hε hs v‖ := by
    rw [qh] at g'
    nlinarith [hsN_nonneg C,norm_nonneg (phiMap (n:=n) (M:=M) hε hs v)]
  -- the chart is close to the identity
  have hA1 := chartA_sub_one (n:=n) (M:=M) hε hs hsm
  have hA2 := chartA_norm (n:=n) (M:=M) hε hs hsm
  set a := ‖chartA (n:=n) (M:=M) hε hs‖ with ha
  have a0 : 0 ≤ a := norm_nonneg _
  have aW : a ≤ 1+2*stiffW 1 1 := by nlinarith [sq_nonneg (a-1)]
  have q := chart_sub_le (chartA (n:=n) (M:=M) hε hs) (toMat v)
  rw [← ha] at q
  have hd : 0 ≤ ε*hexD := mul_nonneg hε D0
  have f : ‖chartA (n:=n) (M:=M) hε hs-1‖*(2+a) ≤ 1/2 := by
    calc ‖chartA (n:=n) (M:=M) hε hs-1‖*(2+a) ≤ ε*hexD*(3+2*stiffW 1 1) :=
          mul_le_mul hA1 (by linarith) (by positivity) hd
      _ ≤ 1/2 := by simp only [w] at hw; nlinarith
  have hCY : hsN (C-toMat v) ≤ 1/2*hsN (toMat v) := by
    rw [show C=(chartMat (chartA (n:=n) (M:=M) hε hs))ᵀ*toMat v*chartMat (chartA (n:=n) (M:=M) hε hs) from
      toHartree_eq hε hs (toMat v)]
    exact q.trans (mul_le_mul_of_nonneg_right f (hsN_nonneg _))
  have t := hsN_sub C (C-toMat v)
  rw [sub_sub_cancel] at t
  have hv1 : ‖v‖=hsN (toMat v) := by
    have := eu_norm_mat v
    nlinarith [norm_nonneg v,hsN_nonneg (toMat v),sq_nonneg (‖v‖-hsN (toMat v))]
  rw [hv1]
  linarith

/-! ### The second bound: testing against `h` -/

section adj
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]

theorem adjoint_left_inv {S K : W →L[ℝ] W} (h : S.comp K=ContinuousLinearMap.id ℝ W) (g : W) :
    ContinuousLinearMap.adjoint K (ContinuousLinearMap.adjoint S g)=g := by
  refine ext_inner_right ℝ fun w => ?_
  rw [ContinuousLinearMap.adjoint_inner_left,ContinuousLinearMap.adjoint_inner_left]
  have := congrArg (fun T => T w) h
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply] at this
  rw [this]

theorem norm_sq_adjoint (S : W →L[ℝ] W) (B : W) :
    ‖S B‖^2=⟪B,ContinuousLinearMap.adjoint S (S B)⟫_ℝ := by
  rw [← real_inner_self_eq_norm_sq,ContinuousLinearMap.adjoint_inner_right]

theorem norm_adjoint_le {S : W →L[ℝ] W} {C : ℝ} (hS : ‖S‖ ≤ C) (g : W) :
    ‖ContinuousLinearMap.adjoint S g‖ ≤ C*‖g‖ := by
  refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rw [LinearIsometryEquiv.norm_map]; exact hS

end adj

section src
variable {n M : ℕ} [NeZero M] {ε : ℝ} (hε : 0≤ε) (hs : 3*ε<(1:ℝ)^4)

/-- **Testing against `h`**: `2⟨B,ΦY⟩²≤⟨ΦY,𝒦ΦY⟩=n·4⟨Y,Y⟩_face`. -/
theorem source_pair (u : quadSpace (n:=n) (M:=M) one_pos zero_le_one hε hs)
    {Y : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ} (hY : SectorSym Y)
    (hu : exTrial hε Y=(u : Lp ℝ 2 (gibbs n M 1 1 ε))) :
    2*⟪sourceVec (n:=n) (M:=M) one_pos zero_le_one hε hs,u⟫_ℝ^2 ≤ (n:ℝ)*(4*faceFrob Y Y) := by
  have e1 : ⟪sourceVec (n:=n) (M:=M) one_pos zero_le_one hε hs,u⟫_ℝ=
      ∫ x,transitSource x*exQuad ε Y x ∂gibbs n M 1 1 ε := by
    rw [Submodule.coe_inner,sourceVec_val,← hu]
    exact real_trial_inner one_pos zero_le_one hε transit_source_temperate (exQuad_temperate ε Y)
  have c := physical_transit_source_cost (n:=n) (M:=M) one_pos zero_le_one hε (exQuad_temperate ε Y)
  have e2 : (∫ x,exQuad ε Y x*(-(n:ℝ)*generator 1 1 ε 0 (exQuad ε Y) x) ∂gibbs n M 1 1 ε)=
      (n:ℝ)*(4*faceFrob Y Y) := by
    have e : (fun x => exQuad ε Y x*(-(n:ℝ)*generator 1 1 ε 0 (exQuad ε Y) x))=
        fun x => (n:ℝ)*(exQuad ε Y x*(-generator 1 1 ε 0 (exQuad ε Y) x)) := by
      funext x; ring
    rw [e,integral_const_mul,exact_quad_form hε hY.1 hY.1,liouv_skew (energyRoot_symm ε)]
    ring
  rw [e1]
  linarith

theorem arith_aux {a b c d e r t x y : ℝ} (sp : a ≤ c) (E : b=d+e) (h2 : d=c) (b3 : t ≤ e)
    (key : t=-(r*y^2)) (hxy : x=y) : a ≤ b+r*x^2 := by
  subst hxy; linarith

/-- **The energy of `K_e^*u` with the test against `h`**:
`2⟨B,u⟩²≤⟨K_e^*u,u⟩+nε²·2Q‖u‖²` on `quadSpace`. -/
theorem source_energy {Q : ℝ} (hQ : ‖psiMap (n:=n) (M:=M) hε hs‖ ≤ Q)
    (low : ∀ v : QSpace n M,(toMat v)ᵀ=toMat v → ‖v‖ ≤ 2*‖phiMap (n:=n) (M:=M) hε hs v‖)
    (u : quadSpace (n:=n) (M:=M) one_pos zero_le_one hε hs) :
    2*⟪sourceVec (n:=n) (M:=M) one_pos zero_le_one hε hs,u⟫_ℝ^2 ≤
      ⟪ContinuousLinearMap.adjoint (effectiveMatrix (n:=n) (M:=M) one_pos zero_le_one hε hs) u,u⟫_ℝ+
        ((n:ℝ)*ε^2*(2*Q))*‖u‖^2 := by
  have h := quadSpace_exact (n:=n) (M:=M) hε hs u
  obtain ⟨Y,hY,hYu⟩ := h
  have sp := source_pair (n:=n) (M:=M) hε hs u hY hYu
  have hy₀ : ofMat (n:=n) (M:=M) Y ∈ secSub (n:=n) (M:=M) := hY
  have uy : (⟨phiMap (n:=n) (M:=M) hε hs (ofMat Y),phiMap_mem hε hs hy₀⟩ :
      quadSpace (n:=n) (M:=M) one_pos zero_le_one hε hs)=u :=
    Subtype.ext ((phiMap_apply (n:=n) (M:=M) hε hs (ofMat Y)).trans hYu)
  subst uy
  have ef := effective_phi (n:=n) (M:=M) hε hs hy₀ hy₀
  have fl : frob (liouv (energyRoot n M ε) (toMat (ofMat (n:=n) (M:=M) Y))) (toMat (ofMat (n:=n) (M:=M) Y))=0 := by
    rw [frob_comm]; exact liouv_skew (energyRoot_symm ε) _
  have ff : faceFrob (toMat (ofMat (n:=n) (M:=M) Y)) (toMat (ofMat (n:=n) (M:=M) Y))=faceFrob Y Y := rfl
  have Q0 : 0 ≤ Q := (norm_nonneg _).trans hQ
  have nu : ‖(⟨phiMap (n:=n) (M:=M) hε hs (ofMat Y),phiMap_mem hε hs hy₀⟩ :
      quadSpace (n:=n) (M:=M) one_pos zero_le_one hε hs)‖=‖phiMap (n:=n) (M:=M) hε hs (ofMat Y)‖ := rfl
  have e3 : ⟪ContinuousLinearMap.adjoint (effectiveMatrix (n:=n) (M:=M) one_pos zero_le_one hε hs)
      (⟨phiMap (n:=n) (M:=M) hε hs (ofMat Y),phiMap_mem hε hs hy₀⟩ : quadSpace (n:=n) (M:=M) one_pos zero_le_one hε hs),
      ⟨phiMap (n:=n) (M:=M) hε hs (ofMat Y),phiMap_mem hε hs hy₀⟩⟫_ℝ=
      ⟪((ContinuousLinearMap.adjoint (effectiveMatrix (n:=n) (M:=M) one_pos zero_le_one hε hs)
        ⟨phiMap (n:=n) (M:=M) hε hs (ofMat Y),phiMap_mem hε hs hy₀⟩ : quadSpace (n:=n) (M:=M) one_pos zero_le_one hε hs) :
          Lp ℝ 2 (gibbs n M 1 1 ε)),phiMap (n:=n) (M:=M) hε hs (ofMat Y)⟫_ℝ := rfl
  have E := e3.trans ef
  have h2 : (n:ℝ)*(2*frob (liouv (energyRoot n M ε) (toMat (ofMat (n:=n) (M:=M) Y))) (toMat (ofMat (n:=n) (M:=M) Y))+
      4*faceFrob (toMat (ofMat (n:=n) (M:=M) Y)) (toMat (ofMat (n:=n) (M:=M) Y)))=(n:ℝ)*(4*faceFrob Y Y) := by
    rw [fl,ff]; ring
  have ly := low (ofMat Y) hY.1
  have b2 : |⟪phiMap (n:=n) (M:=M) hε hs (ofMat Y),psiMap (n:=n) (M:=M) hε hs (ofMat Y)⟫_ℝ| ≤
      ‖phiMap (n:=n) (M:=M) hε hs (ofMat Y)‖*(Q*(2*‖phiMap (n:=n) (M:=M) hε hs (ofMat Y)‖)) := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    refine mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ _).trans ?_) (norm_nonneg _)
    exact mul_le_mul hQ ly (norm_nonneg _) Q0
  have nε0 : 0 ≤ (n:ℝ)*ε^2 := by positivity
  have b3 := mul_le_mul_of_nonneg_left (abs_le.mp b2).1 nε0
  have key : (n:ℝ)*ε^2*(-(‖phiMap (n:=n) (M:=M) hε hs (ofMat Y)‖*(Q*(2*‖phiMap (n:=n) (M:=M) hε hs (ofMat Y)‖))))=
      -(((n:ℝ)*ε^2*(2*Q))*‖phiMap (n:=n) (M:=M) hε hs (ofMat Y)‖^2) := by ring
  exact arith_aux sp E h2 b3 key nu

theorem inv_source_abs {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    {S K : W →L[ℝ] W} (hST : S.comp K=ContinuousLinearMap.id ℝ W) (B : W) {C1 R : ℝ} (hS : ‖S‖ ≤ C1)
    (hR : 0 ≤ R) (e : ∀ u,2*⟪B,u⟫_ℝ^2 ≤ ⟪ContinuousLinearMap.adjoint K u,u⟫_ℝ+R*‖u‖^2) :
    2*‖S B‖^2 ≤ C1+R*C1^2 := by
  have gu0 := norm_sq_adjoint S B
  generalize S B=g at gu0 ⊢
  have Ku := adjoint_left_inv hST g
  have un := norm_adjoint_le hS g
  generalize ContinuousLinearMap.adjoint S g=u at gu0 Ku un
  have eu := e u
  rw [Ku,← gu0] at eu
  have b1 : ⟪g,u⟫_ℝ ≤ ‖g‖*‖u‖ := real_inner_le_norm g u
  have C10 : 0 ≤ C1 := (norm_nonneg _).trans hS
  have gu1 : ‖g‖*‖u‖ ≤ C1*‖g‖^2 := by nlinarith [norm_nonneg g]
  have u2 : ‖u‖^2 ≤ (C1*‖g‖)^2 := pow_le_pow_left₀ (norm_nonneg _) un 2
  have key : (2*‖g‖^2)*‖g‖^2 ≤ (C1+R*C1^2)*‖g‖^2 := by
    nlinarith [mul_le_mul_of_nonneg_left u2 hR]
  rcases (norm_nonneg g).lt_or_eq with h | h
  · exact le_of_mul_le_mul_right key (by positivity)
  · rw [← h]; norm_num; positivity

/-- **The second bound of (stable)** for one slab: if `SK_e=1`, `‖S‖≤C₁`,
`‖Ψ‖≤Q` and `‖y‖≤2‖Φy‖`, then `2‖SB‖²≤C₁+nε²·2QC₁²`. -/
theorem source_inv_sq {S : quadSpace (n:=n) (M:=M) one_pos zero_le_one hε hs →L[ℝ]
      quadSpace (n:=n) (M:=M) one_pos zero_le_one hε hs}
    (hST : S.comp (effectiveMatrix (n:=n) (M:=M) one_pos zero_le_one hε hs)=ContinuousLinearMap.id ℝ _)
    {C1 Q : ℝ} (hS : ‖S‖ ≤ C1) (hQ : ‖psiMap (n:=n) (M:=M) hε hs‖ ≤ Q)
    (low : ∀ v : QSpace n M,(toMat v)ᵀ=toMat v → ‖v‖ ≤ 2*‖phiMap (n:=n) (M:=M) hε hs v‖) :
    2*‖S (sourceVec (n:=n) (M:=M) one_pos zero_le_one hε hs)‖^2 ≤ C1+((n:ℝ)*ε^2*(2*Q))*C1^2 :=
  inv_source_abs hST _ hS (by have := (norm_nonneg _).trans hQ; positivity) (source_energy hε hs hQ low)

end src

/-! ### The contradiction along a sequence -/

theorem eps_zero {n : ℕ → ℕ} {ε : ℕ → ℝ} (hn : Tendsto (fun k => (n k:ℝ)) atTop atTop) (hε : ∀ k,0 ≤ ε k)
    {ℓ : ℝ} (nε : Tendsto (fun k => (n k:ℝ)*ε k^2) atTop (𝓝 ℓ)) : Tendsto ε atTop (𝓝 0) := by
  have inv : Tendsto (fun k => ((n k:ℝ))⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hn
  have ev : ∀ᶠ k in atTop,(0:ℝ)<n k := hn.eventually (eventually_gt_atTop 0)
  have te : Tendsto (fun k => ε k^2) atTop (𝓝 0) := by
    have := nε.mul inv
    rw [mul_zero] at this
    refine this.congr' ?_
    filter_upwards [ev] with k hk
    field_simp
  have := (Real.continuous_sqrt.tendsto 0).comp te
  simp only [Real.sqrt_zero] at this
  exact this.congr fun k => by simp [Function.comp,Real.sqrt_sq (hε k)]

theorem tz_mul {f : ℕ → ℝ} (c : ℝ) (h : Tendsto f atTop (𝓝 0)) :
    Tendsto (fun k => c*f k) atTop (𝓝 0) := by
  simpa using h.const_mul c

theorem z_aux {N z φ K P : ℝ} (np : 0<N) (hz : z ≤ (1/(2*N))*(φ^2*K)) (hφ : φ ≤ P) (φ0 : 0 ≤ φ)
    (K0 : 0 ≤ K) : N*z ≤ 1/2*P^2*K := by
  have e : N*((1/(2*N))*(φ^2*K))=1/2*(φ^2*K) := by field_simp
  have b2 := pow_le_pow_left₀ φ0 hφ 2
  calc N*z ≤ N*((1/(2*N))*(φ^2*K)) := mul_le_mul_of_nonneg_left hz np.le
    _ = 1/2*(φ^2*K) := e
    _ ≤ 1/2*(P^2*K) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right b2 K0) (by norm_num)
    _ = 1/2*P^2*K := by ring

theorem d_aux {d Ψ φy φ y Q P : ℝ} (hd : d ≤ 1/2*(Ψ*φy)) (hΨ : Ψ ≤ Q) (hφy : φy ≤ φ*y) (hy : y=1)
    (hφ : φ ≤ P) (Ψ0 : 0 ≤ Ψ) (φy0 : 0 ≤ φy) : d ≤ 1/2*(Q*P) := by
  subst hy
  have : Ψ*φy ≤ Q*P := mul_le_mul hΨ (by linarith) φy0 (Ψ0.trans hΨ)
  linarith

theorem sn_aux {s c A C : ℝ} {m : ℕ} (hs : s ≤ π*((m+1:ℕ):ℝ)/(c*(1/2))) (c0 : 0<c)
    (hC : C=2*π/c*(1+2*|A|)) : s ≤ C*((m:ℝ)+1) := by
  subst hC
  push_cast at hs
  have e : π*((m:ℝ)+1)/(c*(1/2))=2*π/c*((m:ℝ)+1) := by field_simp
  rw [e] at hs
  refine hs.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  exact le_mul_of_one_le_right (by positivity) (by linarith [abs_nonneg A])

theorem bs_aux {s c A C : ℝ} {m : ℕ} (hs : s ≤ 2*|A| * π*Real.sqrt ((m+1:ℕ):ℝ)/(c*(1/2))) (c0 : 0<c)
    (hC : C=2*π/c*(1+2*|A|)) : s ≤ C*Real.sqrt ((m:ℝ)+1) := by
  subst hC
  push_cast at hs
  have e : 2*|A| * π*Real.sqrt ((m:ℝ)+1)/(c*(1/2))=2*π/c*(2*|A|)*Real.sqrt ((m:ℝ)+1) := by field_simp
  rw [e] at hs
  refine hs.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

set_option maxHeartbeats 1000000 in
/-- **The contradiction of (stable) along a sequence**, with uniform
constants: no sequence of unit vectors `u` of `quadSpace` has
`‖K_e^*u‖→0` once `n→∞`, `n≤AM`, `nε²→ℓ>0` and `ε` is small with
`εn` large. -/
theorem stable_seq {A : ℝ} (hA : 0 ≤ A) {ℓ : ℝ} (hℓ : 0<ℓ) :
    ∃ e>0,∃ A0 : ℝ,∀ {m n : ℕ → ℕ} [∀ j,NeZero (m j)] {ε : ℕ → ℝ} (hε : ∀ k,0 ≤ ε k)
      (hs : ∀ k,3*ε k<(1:ℝ)^4),Tendsto m atTop atTop → Tendsto n atTop atTop →
      (∀ k,(n k:ℝ) ≤ A*m (n k)) → (∀ k,0<n k) → Tendsto (fun k => (n k:ℝ)*ε k^2) atTop (𝓝 ℓ) →
      (∀ k,0<ε k ∧ ε k ≤ e ∧ A0 ≤ ε k*((n k+1:ℕ):ℝ)) →
      ∀ u : ∀ k,quadSpace (n:=n k) (M:=m (n k)) one_pos zero_le_one (hε k) (hs k),(∀ k,‖u k‖=1) →
      ¬ Tendsto (fun k => ‖ContinuousLinearMap.adjoint
        (effectiveMatrix (n:=n k) (M:=m (n k)) one_pos zero_le_one (hε k) (hs k)) (u k)‖) atTop (𝓝 0) := by
  obtain ⟨ε0,ε00,A0,c,Aw,c0,hwin⟩ := stable_window_par
  obtain ⟨εφ,εφ0,hφb⟩ := phiMap_bound
  obtain ⟨εψ,εψ0,Q,hψb⟩ := psiMap_bound hA
  refine ⟨min (min ε0 εφ) εψ,by positivity,A0,fun {m n} _ {ε} hε hs hm hn hnM hn0 nε hgood u hu hK0 => ?_⟩
  have g0 (k : ℕ) : ε k ≤ ε0 := (hgood k).2.1.trans ((min_le_left _ _).trans (min_le_left _ _))
  have gφ (k : ℕ) : ε k ≤ εφ := (hgood k).2.1.trans ((min_le_left _ _).trans (min_le_right _ _))
  have gψ (k : ℕ) : ε k ≤ εψ := (hgood k).2.1.trans (min_le_right _ _)
  have hnR : Tendsto (fun k => (n k:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  have hε0 := eps_zero hnR hε nε
  obtain ⟨P,hP⟩ : ∃ P : ℝ,P=2*(1+2*stiffW 1 1) := ⟨_,rfl⟩
  have hφb' : ∀ (n M : ℕ) [NeZero M] {ε : ℝ} (hε : 0≤ε) (hs : 3*ε<(1:ℝ)^4),ε ≤ εφ →
      ‖phiMap (n:=n) (M:=M) hε hs‖ ≤ P := by
    intro n M _ ε hε hs h; rw [hP]; exact hφb n M hε hs h
  -- the normalized exact coefficients
  have U (k : ℕ) := exact_unit (n:=n k) (M:=m (n k)) (hε k) (hs k) (hn0 k) (u k) (hu k)
  choose y hys hy z heq hzb using U
  have hzt : Tendsto (fun k => (n k:ℝ)*‖z k‖) atTop (𝓝 0) := by
    have t := tz_mul (1/2*P^2) hK0
    refine squeeze_zero (fun k => mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)) (fun k => ?_) t
    exact z_aux (Nat.cast_pos.mpr (hn0 k)) (hzb k) (hφb' (n k) (m (n k)) (hε k) (hs k) (gφ k)) (norm_nonneg _)
      (norm_nonneg _)
  have dbd (k : ℕ) : ‖dVec (n:=n k) (M:=m (n k)) (hε k) (hs k) (y k)‖ ≤ 1/2*(Q*P) :=
    d_aux (dVec_norm (hε k) (hs k) (y k)) (hψb (n k) (m (n k)) (hnM k) (hε k) (hs k) (gψ k))
      (ContinuousLinearMap.le_opNorm (phiMap (n:=n k) (M:=m (n k)) (hε k) (hs k)) (y k)) (hy k)
      (hφb' (n k) (m (n k)) (hε k) (hs k) (gφ k)) (norm_nonneg _) (norm_nonneg _)
  obtain ⟨hB,hK⟩ := exact_pre hε hs hnR nε y z hy heq hzt dbd
  -- the window data with `θ_*=1/2`
  have W (k : ℕ) := hwin (m (n k)) (hgood k).1 (g0 k) (n k) (hgood k).2.2
  choose φw θw orth hθ eig hφ hθn par hS using W
  have W2 (k : ℕ) := hS k (1/2) (by norm_num)
  choose S hSK hSE hSa hSN hBS hT using W2
  obtain ⟨C,hCd⟩ : ∃ C : ℝ,C=2*π/c*(1+2*|Aw|) := ⟨_,rfl⟩
  have C0 : 0 ≤ C := by rw [hCd]; positivity
  have hSN' (k : ℕ) : ‖S k‖ ≤ C*((n k:ℝ)+1) := sn_aux (hSN k) c0 hCd
  have hBS' (k : ℕ) : ‖bMap.comp (S k)‖ ≤ C*Real.sqrt ((n k:ℝ)+1) := bs_aux (hBS k) c0 hCd
  have ret := exact_ret hε hs hm hn hA hnM hε0 y hy hys hK hB
  have eqc := exact_eq hε hs hm hn hA hnM hε0 y hy hys hK hB (fun k => eMap (φw k) (θw k) (1/2))
    (fun k => eMap_inner (orth k) (hφ k) (hθn k) (1/2)) (fun k => eMap_idem (orth k) (hφ k) (hθn k) (1/2))
    (fun k => eMap_opp (φw k) (θw k) (1/2))
  obtain ⟨h0,-,hE⟩ := exact_chain hε hs hn0 hℓ C0 nε (fun k => eMap (φw k) (θw k) (1/2)) S hSK hSE hSa hSN'
    hBS' hT y z hy heq hzt dbd ret eqc
  have hθπ : (1/2:ℝ) ≤ π/2 := by linarith [Real.pi_gt_three]
  have hθs : 3/4 ≤ Real.cos (1/2) := by linarith [Real.one_sub_sq_div_two_le_cos (x:=1/2)]
  exact stable_contra hε hs hm hn hA hnM hε0 y hy hys hK hB h0 hθπ hθs φw θw orth hθ eig hφ hθn par hE


theorem unit_of_lt {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {T : W →L[ℝ] W} {c : ℝ}
    {u : W} (hu : ‖T u‖<c*‖u‖) : ∃ w : W,‖w‖=1 ∧ ‖T w‖ ≤ c := by
  have u0 : u ≠ 0 := by
    rintro rfl; simp at hu
  refine ⟨‖u‖⁻¹ • u,?_,?_⟩
  · rw [norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ (norm_ne_zero_iff.mpr u0)]
  · rw [map_smul,norm_smul,norm_inv,norm_norm]
    have hp : 0<‖u‖ := norm_pos_iff.mpr u0
    rw [inv_mul_le_iff₀ hp]; linarith

theorem final_aux {s g c Q L ν : ℝ} (hS : s ≤ 1/c) (q : 2*g^2 ≤ 1/c+(ν*(2*|Q|))*(1/c)^2) (hν : ν ≤ L)
    (Q0 : 0 ≤ |Q|) (c0 : 0 ≤ 1/c) (g0 : 0 ≤ g) :
    s+g ≤ 1/c+Real.sqrt ((1/c+(L*(2*|Q|))*(1/c)^2)/2) := by
  have h : g^2 ≤ (1/c+(L*(2*|Q|))*(1/c)^2)/2 := by
    have : ν*(2*|Q|)*(1/c)^2 ≤ L*(2*|Q|)*(1/c)^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hν (by positivity)) (by positivity)
    linarith
  have := Real.le_sqrt_of_sq_le h
  linarith

/-! ### Finite dimensionality gives the inverse bound -/

/-- A unit vector `u` of `quadSpace` with `‖K_e^*u‖≤r`. -/
def BadAt (n M : ℕ) {ε : ℝ} (hε : 0≤ε) (r : ℝ) : Prop :=
  ∃ (_ : NeZero M),∃ hs : 3*ε<(1:ℝ)^4,∃ u : quadSpace (n:=n) (M:=M) one_pos zero_le_one hε hs,
    ‖u‖=1 ∧ ‖ContinuousLinearMap.adjoint (effectiveMatrix (n:=n) (M:=M) one_pos zero_le_one hε hs) u‖ ≤ r

theorem badAt_mono {n M : ℕ} {ε : ℝ} {hε : 0≤ε} {r r' : ℝ} (h : r ≤ r') : BadAt n M hε r → BadAt n M hε r' := by
  unfold BadAt
  intro hb
  obtain ⟨i,hs,u,hu,hK⟩ := hb
  exact ⟨i,hs,u,hu,hK.trans h⟩

theorem le_inv_succ {i j : ℕ} (h : i ≤ j) : 1/((j:ℝ)+1) ≤ 1/((i:ℝ)+1) :=
  one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right h 1)

theorem eps_good {n : ℕ → ℕ} {ε : ℕ → ℝ} (hn : Tendsto n atTop atTop) (hε : ∀ k,0 ≤ ε k) {ℓ : ℝ} (hℓ : 0<ℓ)
    (nε : Tendsto (fun k => (n k:ℝ)*ε k^2) atTop (𝓝 ℓ)) {e A0 : ℝ} (e0 : 0<e) :
    ∀ᶠ k in atTop,0<n k ∧ 0<ε k ∧ ε k ≤ e ∧ A0 ≤ ε k*((n k+1:ℕ):ℝ) := by
  have hnR : Tendsto (fun k => (n k:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  have te := eps_zero hnR hε nε
  have h1 := hn.eventually (eventually_gt_atTop 0)
  have h2 : ∀ᶠ k in atTop,ℓ/2<(n k:ℝ)*ε k^2 := nε.eventually (lt_mem_nhds (by linarith))
  have h3 := te.eventually (Iic_mem_nhds e0)
  have h4 := te.eventually (Iic_mem_nhds (by positivity : (0:ℝ)<ℓ/(2*(|A0|+1))))
  filter_upwards [h1,h2,h3,h4] with k k1 k2 k3 k4
  have ep : 0<ε k := by
    rcases (hε k).lt_or_eq with h | h
    · exact h
    · rw [← h] at k2; norm_num at k2; linarith
  refine ⟨k1,ep,k3,?_⟩
  have a1 : 0 < |A0|+1 := by positivity
  have k5 : ε k*(|A0|+1) ≤ ℓ/2 := by
    have := mul_le_mul_of_nonneg_right k4 a1.le
    have e1 : ℓ/(2*(|A0|+1))*(|A0|+1)=ℓ/2 := by field_simp
    linarith
  have k6 : |A0|+1 < ε k*(n k:ℝ) := by
    by_contra hc
    push_neg at hc
    have : (n k:ℝ)*ε k^2 ≤ ε k*(|A0|+1) := by nlinarith
    linarith
  push_cast
  nlinarith [le_abs_self A0]

set_option maxHeartbeats 1000000 in
/-- **"Finite dimensionality gives the inverse bound"**: along the
sequences of (stable), `‖K_e^*u‖≥c‖u‖` for all large indices. -/
theorem stable_lower {ℓ : ℝ} (hℓ : 0<ℓ) (nS MS : ℕ → ℕ) [∀ k,NeZero (MS k)] (εS : ℕ → ℝ) (a b : ℝ)
    (ha : 0<a) (hn : Tendsto nS atTop atTop) (hab : ∀ k,a*(nS k:ℝ) ≤ MS k ∧ (MS k:ℝ) ≤ b*nS k)
    (hε : ∀ k,0 ≤ εS k) (hnε : Tendsto (fun k => (nS k:ℝ)*εS k^2) atTop (𝓝 ℓ)) :
    ∃ c>0,∀ᶠ k in atTop,∀ hs : 3*εS k<(1:ℝ)^4,
      ∀ u : quadSpace (n:=nS k) (M:=MS k) one_pos zero_le_one (hε k) hs,
        c*‖u‖ ≤ ‖ContinuousLinearMap.adjoint (effectiveMatrix (n:=nS k) (M:=MS k) one_pos zero_le_one (hε k) hs) u‖ := by
  classical
  have hA : 0 ≤ a⁻¹ := (inv_pos.2 ha).le
  have hnM (k : ℕ) : (nS k:ℝ) ≤ a⁻¹*MS k := by
    rw [← div_eq_inv_mul,le_div_iff₀ ha]; linarith [(hab k).1]
  obtain ⟨e,e0,A0,hseq⟩ := stable_seq hA hℓ
  have good := eps_good (A0:=A0) hn hε hℓ hnε e0
  by_contra hcon
  have hcon' : ∀ c>0,∃ᶠ k in atTop,∃ hs : 3*εS k<(1:ℝ)^4,
      ∃ u : quadSpace (n:=nS k) (M:=MS k) one_pos zero_le_one (hε k) hs,
        ‖ContinuousLinearMap.adjoint (effectiveMatrix (n:=nS k) (M:=MS k) one_pos zero_le_one (hε k) hs) u‖ <
          c*‖u‖ := by
    intro c c0
    by_contra h
    rw [Filter.not_frequently] at h
    exact hcon ⟨c,c0,h.mono fun k hk hs u => not_lt.mp fun hl => hk ⟨hs,u,hl⟩⟩
  have freq (j : ℕ) : ∃ᶠ k in atTop,(0<nS k ∧ 0<εS k ∧ εS k ≤ e ∧ A0 ≤ εS k*((nS k+1:ℕ):ℝ)) ∧
      BadAt (nS k) (MS k) (hε k) (1/((j:ℝ)+1)) := by
    refine ((hcon' (1/((j:ℝ)+1)) (by positivity)).and_eventually good).mono fun k hk => ?_
    obtain ⟨⟨hs,u,hu⟩,hg⟩ := hk
    obtain ⟨w,hw,hKw⟩ := unit_of_lt hu
    exact ⟨hg,inferInstance,hs,w,hw,hKw⟩
  obtain ⟨φ₁,φ₁s,hφ₁⟩ := Filter.extraction_forall_of_frequently freq
  obtain ⟨ψ,ψs,hψn⟩ := Filter.strictMono_subseq_of_tendsto_atTop (hn.comp φ₁s.tendsto_atTop)
  -- the transverse size as a function of the length
  obtain ⟨m,hmd⟩ : ∃ m : ℕ → ℕ,∀ N,m N=if h : ∃ i,nS (φ₁ (ψ i))=N then MS (φ₁ (ψ (Nat.find h))) else N+1 :=
    ⟨_,fun N => rfl⟩
  have hmn (i : ℕ) : m (nS (φ₁ (ψ i)))=MS (φ₁ (ψ i)) := by
    have h : ∃ j,nS (φ₁ (ψ j))=nS (φ₁ (ψ i)) := ⟨i,rfl⟩
    have e1 : Nat.find h=i := hψn.injective (Nat.find_spec h)
    rw [hmd,dif_pos h,e1]
  have bad (i : ℕ) : BadAt (nS (φ₁ (ψ i))) (m (nS (φ₁ (ψ i)))) (hε (φ₁ (ψ i))) (1/((i:ℝ)+1)) := by
    rw [hmn i]
    exact badAt_mono (le_inv_succ (ψs.id_le i)) (hφ₁ (ψ i)).2
  have hm0 (N : ℕ) : NeZero (m N) := by
    rw [hmd]
    split_ifs
    · infer_instance
    · exact ⟨Nat.succ_ne_zero N⟩
  have hm : Tendsto m atTop atTop := by
    rw [← tendsto_natCast_atTop_iff (R:=ℝ)]
    refine tendsto_atTop_mono (fun N => ?_)
      ((tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop (lt_min ha one_pos))
    rw [hmd]
    split_ifs with h
    · have e1 := Nat.find_spec h
      have h1 := (hab (φ₁ (ψ (Nat.find h)))).1
      rw [e1] at h1
      have := mul_le_mul_of_nonneg_right (min_le_left a 1) (Nat.cast_nonneg (α:=ℝ) N)
      linarith
    · have := mul_le_mul_of_nonneg_right (min_le_right a 1) (Nat.cast_nonneg (α:=ℝ) N)
      push_cast; linarith
  unfold BadAt at bad
  choose inst hs u hu hK using bad
  haveI : ∀ N,NeZero (m N) := hm0
  have φs : StrictMono (fun i => φ₁ (ψ i)) := φ₁s.comp ψs
  refine hseq (m:=m) (n:=fun i => nS (φ₁ (ψ i))) (fun i => hε (φ₁ (ψ i))) hs hm hψn.tendsto_atTop
    (fun i => by rw [hmn i]; exact hnM _) (fun i => (hφ₁ (ψ i)).1.1) (hnε.comp φs.tendsto_atTop)
    (fun i => (hφ₁ (ψ i)).1.2) u hu ?_
  exact squeeze_zero (fun i => norm_nonneg _) hK tendsto_one_div_add_atTop_nhds_zero_nat

/-- **Estimate 4.1 (stable)** for the original model: for every `ℓ>0`,
along any sequence with `n→∞`, `aN ≤ M ≤ bN` and `nε²→ℓ`, eventually `K_e`
is invertible on the symmetry sector with `‖K_e^{-1}‖+‖K_e^{-1}B‖ ≤ C_ℓ`. -/
theorem stable_estimate {ℓ : ℝ} (hℓ : 0<ℓ) : StableEstimate ℓ := by
  intro nS MS _ εS a b ha hn hab hε hnε
  obtain ⟨c,c0,hlow⟩ := stable_lower hℓ nS MS εS a b ha hn hab hε hnε
  obtain ⟨εl,εl0,hlo⟩ := phiMap_lower
  have hA : 0 ≤ a⁻¹ := (inv_pos.2 ha).le
  obtain ⟨εψ,εψ0,Q,hψb⟩ := psiMap_bound hA
  have hnR : Tendsto (fun k => (nS k:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  have te := eps_zero hnR hε hnε
  refine ⟨1/c+Real.sqrt ((1/c+((ℓ+1)*(2*|Q|))*(1/c)^2)/2),?_⟩
  filter_upwards [hlow,te.eventually (Iic_mem_nhds εl0),te.eventually (Iic_mem_nhds εψ0),
    hnε.eventually (Iic_mem_nhds (by linarith : ℓ<ℓ+1))] with k h1 h2 h3 h4 hs
  have low : ∀ u,c*‖u‖ ≤ ‖effectiveMatrix (n:=nS k) (M:=MS k) one_pos zero_le_one (hε k) hs u‖ := fun u => by
    have := adjoint_lower_of_lower c0 (h1 hs) u
    rwa [ContinuousLinearMap.adjoint_adjoint] at this
  obtain ⟨S,TS,ST,hS⟩ := inverse_bound_of_lower c0 low
  refine ⟨S,TS,ST,?_⟩
  have hnM : (nS k:ℝ) ≤ a⁻¹*MS k := by
    rw [← div_eq_inv_mul,le_div_iff₀ ha]; linarith [(hab k).1]
  have q := source_inv_sq (hε k) hs ST hS ((hψb (nS k) (MS k) hnM (hε k) hs h3).trans (le_abs_self Q))
    (hlo (nS k) (MS k) (hε k) hs h2)
  exact final_aux hS q h4 (abs_nonneg Q) (by positivity) (norm_nonneg _)

end
end SlabHeat3D.EulerSum
