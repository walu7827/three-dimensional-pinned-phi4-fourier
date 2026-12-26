import SlabHeat3D.M4GrShiftLeg
import SlabHeat3D.M4GrLocH

/-!
# M4: changing the cutoff of the insertions in the level inequality

directional.tex, le:dir-return proof: "The same treatment of `\mathcal P_j`, with the truncated
diagonal multiplier commuting with `S_h` up to additive errors, leaves the real part `-λa`, with
periodic approximation and tail at most `CT_*^{-1/6}\|Y_h\|^2`." The test of technical.tex uses the
insertions `\mathcal P_j` with cutoff `T_*`, while the fixed symbol inequality (`level_slab`) is proved
at a fixed cutoff `T`. Here the two are compared leg by leg: by `gr_shift_leg` each
`\mathcal P_jZ` is `\mathsf C(e^{g})Z` up to `ρ`, with `g` the trigonometric approximation, and
`|g'-g|\le T'^{-2}+T^{-2}+|d^{T'}-d^{T}|` (`gsym_sub_le`, `dT_tail`). The one-leg sum of the
difference is read against `S^{⊗j}` as `pair_leg_cs` does: a relative error `j\sqrt c\,ε\sqrt w\,N^S`
without a factor `C^j` (`cSum_pair_rel`). Only the two `ρ` carry `c^j`, and they are `n`-small.
-/

namespace SlabHeat3D
open Finset Matrix Tensor EulerSum FiniteMin ProdBasis
open scoped ComplexConjugate Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

theorem eigMat_sub (σ σ' : SlabGrid n M × Bool → ℂ) :
    eigMat σ-eigMat σ'=eigMat (n:=n) (M:=M) (fun β => σ β-σ' β) := by
  ext x y
  simp only [eigMat,Matrix.sub_apply,← Complex.sub_re,← sum_sub_distrib,sub_mul]

theorem DT_add_eig (ν T : ℝ) {ι : Type*} [Fintype ι] (a τ : ι → ℝ) (z : ι → ℤ × ℤ) :
    DT (n:=n) (M:=M) ν T+eigMat (gdsym ν T a τ z)=eigMat (gsym ν a τ z) := by
  ext x y
  simp only [DT,Kmat,eigMat,gdsym,Matrix.add_apply,← Complex.add_re,← sum_add_distrib,← add_mul,
    add_sub_cancel]

/-- **The weighted reading of a one-leg sum**: `|⟨S^{⊗j}Z,𝖷_{[j]}Z⟩|\le j\sqrt c\,ε\sqrt w\,N^S`. -/
theorem cSum_pair_rel {j : ℕ} {S X : Matrix J J ℝ} (hS : S.PosSemidef) {c ε w : ℝ} (hc : 0 ≤ c) (hε : 0 ≤ ε)
    (hw : 0 ≤ w) (hSc : (c • (1 : Matrix J J ℝ)-S).PosSemidef)
    (hX : ∀ v : J → ℝ,∑ x,(X *ᵥ v) x^2 ≤ ε^2*∑ x,v x^2) (Z : Ten J j)
    (hW : ∀ h,wLeg S h 1 Z ≤ w*inner ℝ (prodOp (fun _ => S) Z) Z) :
    |inner ℝ (prodOp (fun _ => S) Z) (cSum X Z)| ≤ j*(Real.sqrt c*ε*Real.sqrt w)*inner ℝ (prodOp (fun _ => S) Z) Z := by
  set N := inner ℝ (prodOp (fun _ => S) Z) Z
  have hN : 0 ≤ N := prodOp_psd (A:=fun _ => S) (fun _ => hS) Z
  have one : ∀ h,|inner ℝ (prodOp (fun _ => S) Z) (legOp X h Z)| ≤ Real.sqrt c*ε*Real.sqrt w*N := by
    intro h
    refine (pair_leg_cs hS hc hε hSc hX h Z).trans ?_
    have h1 : Real.sqrt (wLeg S h 1 Z) ≤ Real.sqrt w*Real.sqrt N := by
      rw [← Real.sqrt_mul hw]; exact Real.sqrt_le_sqrt (hW h)
    calc Real.sqrt c*ε*Real.sqrt (wLeg S h 1 Z)*Real.sqrt N ≤ Real.sqrt c*ε*(Real.sqrt w*Real.sqrt N)*Real.sqrt N :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity)) (Real.sqrt_nonneg _)
      _ = Real.sqrt c*ε*Real.sqrt w*(Real.sqrt N*Real.sqrt N) := by ring
      _ = _ := by rw [Real.mul_self_sqrt hN]
  have e : inner ℝ (prodOp (fun _ => S) Z) (cSum X Z)=∑ h,inner ℝ (prodOp (fun _ => S) Z) (legOp X h Z) := by
    simp only [cSum,ContinuousLinearMap.sum_apply,inner_sum]
  rw [e]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum fun h _ => one h).trans ?_
  simp [sum_const,card_univ]; ring_nf; rfl

/-- **Changing the cutoff of the insertions**: two trigonometric approximations at cutoffs `T`, `T'`
give insertions whose pairings against `S^{⊗j}` differ by `c^j‖Z‖(ρ+ρ')` and a relative
`j\sqrt c(T'^{-2}+T^{-2}+δ_T)\sqrt w\,N^S`, with `|d^{T'}-d^T|\le δ_T`. -/
theorem ins_switch {ν : ℝ} (hν : 0<ν) {ε : ℝ} (hε : 0≤ε) (hs : 3*ε<ν^4) {T T' δT : ℝ} (hT : 0 ≤ T) (hT' : 0 ≤ T')
    {ι ι' : Type*} [Fintype ι] [Fintype ι'] (H H' : ℝ) (a τ : ι → ℝ) (z : ι → ℤ × ℤ)
    (a' τ' : ι' → ℝ) (z' : ι' → ℤ × ℤ)
    (happ : ∀ (s : Bool) (k : SlabWave),‖dT ν T k s-∑ i,(a i:ℂ)*Complex.exp (Complex.I*(τ i*(waveSign s*om ν k)))*
      (fourier (z i).1 k.2.1*fourier (z i).2 k.2.2)‖ ≤ T^(-2:ℝ))
    (hρ1 : ∃ ρ : ι ≃ ι,∀ i,a (ρ i)=a i ∧ τ (ρ i)=τ i ∧ z (ρ i)=(-(z i).1,(z i).2))
    (hρ2 : ∃ ρ : ι ≃ ι,∀ i,a (ρ i)=a i ∧ τ (ρ i)=τ i ∧ z (ρ i)=((z i).1,-(z i).2))
    (happ' : ∀ (s : Bool) (k : SlabWave),‖dT ν T' k s-∑ i,(a' i:ℂ)*Complex.exp (Complex.I*(τ' i*(waveSign s*om ν k)))*
      (fourier (z' i).1 k.2.1*fourier (z' i).2 k.2.2)‖ ≤ T'^(-2:ℝ))
    (hρ1' : ∃ ρ : ι' ≃ ι',∀ i,a' (ρ i)=a' i ∧ τ' (ρ i)=τ' i ∧ z' (ρ i)=(-(z' i).1,(z' i).2))
    (hρ2' : ∃ ρ : ι' ≃ ι',∀ i,a' (ρ i)=a' i ∧ τ' (ρ i)=τ' i ∧ z' (ρ i)=((z' i).1,-(z' i).2))
    (hdT : ∀ k s,‖dT ν T' k s-dT ν T k s‖ ≤ δT)
    {j : ℕ} (Z : Ten J j) {ρ ρ' : ℝ}
    (hr : ‖grP (hartreeEnergyRoot n M hν zero_le_one hε hs) H a τ z j Z-cSum (DT (n:=n) (M:=M) ν T) Z-
      cSum (eigMat (gdsym (n:=n) (M:=M) ν T a τ z)) Z‖ ≤ ρ)
    (hr' : ‖grP (hartreeEnergyRoot n M hν zero_le_one hε hs) H' a' τ' z' j Z-cSum (DT (n:=n) (M:=M) ν T') Z-
      cSum (eigMat (gdsym (n:=n) (M:=M) ν T' a' τ' z')) Z‖ ≤ ρ')
    {S : Matrix J J ℝ} (hS : S.PosSemidef) {c w : ℝ} (hc : 0 ≤ c) (hw : 0 ≤ w)
    (hSc : (c • (1 : Matrix J J ℝ)-S).PosSemidef) (hSn : ‖S‖ ≤ c)
    (hW : ∀ h,wLeg S h 1 Z ≤ w*inner ℝ (prodOp (fun _ => S) Z) Z) :
    |inner ℝ (prodOp (fun _ => S) Z) (grP (hartreeEnergyRoot n M hν zero_le_one hε hs) H' a' τ' z' j Z)-
      inner ℝ (prodOp (fun _ => S) Z) (grP (hartreeEnergyRoot n M hν zero_le_one hε hs) H a τ z j Z)| ≤
      c^j*‖Z‖*(ρ+ρ')+j*(Real.sqrt c*(T'^(-2:ℝ)+T^(-2:ℝ)+δT)*Real.sqrt w)*inner ℝ (prodOp (fun _ => S) Z) Z := by
  set U := hartreeEnergyRoot n M hν zero_le_one hε hs
  set P := grP U H a τ z j Z
  set P' := grP U H' a' τ' z' j Z
  set A := P-cSum (DT (n:=n) (M:=M) ν T) Z-cSum (eigMat (gdsym (n:=n) (M:=M) ν T a τ z)) Z
  set A' := P'-cSum (DT (n:=n) (M:=M) ν T') Z-cSum (eigMat (gdsym (n:=n) (M:=M) ν T' a' τ' z')) Z
  set X := eigMat (n:=n) (M:=M) (fun β => gsym ν a' τ' z' β-gsym ν a τ z β)
  have hadd : ∀ (A B : Matrix J J ℝ),cSum (A+B) Z=cSum A Z+cSum B Z := fun A B => by
    simp only [cSum,ContinuousLinearMap.sum_apply,legOp_add,ContinuousLinearMap.add_apply,sum_add_distrib]
  have eP : P'-P=A'-A+cSum X Z := by
    have e1 := hadd (DT (n:=n) (M:=M) ν T) (eigMat (gdsym (n:=n) (M:=M) ν T a τ z))
    have e2 := hadd (DT (n:=n) (M:=M) ν T') (eigMat (gdsym (n:=n) (M:=M) ν T' a' τ' z'))
    rw [DT_add_eig] at e1 e2
    have e3 : cSum X Z=cSum (eigMat (gsym ν a' τ' z')) Z-cSum (eigMat (gsym ν a τ z)) Z := by
      rw [cSum_sub,eigMat_sub]
    rw [e3,e1,e2]; simp only [A,A']; abel
  set ε' := T'^(-2:ℝ)+T^(-2:ℝ)+δT
  have hδ : 0 ≤ δT := (norm_nonneg _).trans (hdT (0,0,0) true)
  have hε' : 0 ≤ ε' := by
    have := Real.rpow_nonneg hT (-2:ℝ); have := Real.rpow_nonneg hT' (-2:ℝ); simp only [ε']; linarith
  have hX : ∀ v : J → ℝ,∑ x,(X *ᵥ v) x^2 ≤ ε'^2*∑ x,v x^2 := by
    refine left_vec_norm (eigMat_left fun β => ?_) (fun β => ?_)
    · simp only [gsym_flip,map_sub]
    · have g1 := gsym_approx (n:=n) (M:=M) T a τ z happ hρ1 hρ2 β
      have g2 := gsym_approx (n:=n) (M:=M) T' a' τ' z' happ' hρ1' hρ2' β
      have g3 : ‖dsym (n:=n) (M:=M) ν T' β-dsym ν T β‖ ≤ δT := hdT _ _
      have e : gsym ν a' τ' z' β-gsym ν a τ z β=(gsym ν a' τ' z' β-dsym ν T' β)+(dsym ν T' β-dsym ν T β)-
          (gsym ν a τ z β-dsym ν T β) := by ring
      rw [e]
      refine (norm_sub_le _ _).trans ?_
      refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
      simp only [ε']; linarith
  have hrel := cSum_pair_rel hS hc hε' hw hSc hX Z hW
  have hpn : ‖prodOp (fun _ => S) Z‖ ≤ c^j*‖Z‖ := by
    have := prodOp_norm_le (fun _ => S) (c:=fun _ => c) (fun _ => hc) (fun _ => hSn) Z
    simpa [prod_const,card_univ] using this
  rw [← inner_sub_right,eP,inner_add_right,inner_sub_right]
  have hA : |inner ℝ (prodOp (fun _ => S) Z) A'-inner ℝ (prodOp (fun _ => S) Z) A| ≤ c^j*‖Z‖*(ρ+ρ') := by
    rw [← inner_sub_right]
    refine (abs_real_inner_le_norm _ _).trans ?_
    have : ‖A'-A‖ ≤ ρ+ρ' := (norm_sub_le _ _).trans (by linarith)
    exact mul_le_mul hpn this (norm_nonneg _) (by positivity)
  exact (abs_add_le _ _).trans (add_le_add hA hrel)
