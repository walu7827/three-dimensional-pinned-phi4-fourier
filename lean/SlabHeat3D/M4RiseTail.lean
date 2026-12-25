import SlabHeat3D.M4RetTail

/-!
# M4, le:dir-return: lengthening the return window

The descent is compared with the return `b_0∫_0^{T'}G_{S_s}` for a long window `T'` (`T'=n^c`, so that
the near errors of `desc_rec_all_S` and its far tail are `n`-small), while the one-level inequality of
`level_slab` holds with `∫_0^T` for a fixed large `T`. The difference is the weighted kernel tail:
`b_0⟨Z,∫_T^{T'}G_{S_s}Z⟩≤12b_0j(∫_T^{T'}g_A)N^S+b_0(T'-T)(\text{switch errors})‖Z‖^2`
(`ret_window`): change the weight of the return to the local part `S_l` (`retG_sub`), pay its kernel on
the weighted legs (`retG_tail_int`). With `24b_0∫_T^∞g_A\le ξ/2` the first term fits in half of the
margin (`rise_window`), as in le:dir-return, "without a factor `C^j`".
-/

namespace SlabHeat3D
open Matrix Finset Function FiniteMin Tensor EulerSum
open scoped BigOperators Matrix Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

variable {ν ε : ℝ} (hν : 0<ν) (hε : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one hε hs
local notation "D" => energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs)

/-- **The return over a longer window.** -/
theorem ret_window (i : ℕ) {Ss Sl : Matrix J J ℝ} (hS : Ss.PosSemidef)
    (hS2 : (Ss-(1/2:ℝ) • (1 : Matrix J J ℝ)).PosSemidef) {σ c b0 T T' : ℝ} (hb0 : 0 ≤ b0) (hT : 0 ≤ T)
    (hTT : T ≤ T') (hσ : 0 ≤ σ) (hσc : σ ≤ c) (hSs : ‖Ss‖ ≤ σ) (hSl : ‖Sl‖ ≤ σ)
    (gA : ℝ → ℝ) (hgc : Continuous gA)
    (hA : ∀ t ∈ Set.Icc T T',‖(Matrix.of fun x y => newKer (U)⁻¹ (Sl*flowMat (D)ᵀ t) x y : Matrix J J ℝ)*
      (flowMat (D)ᵀ t)ᵀ‖ ≤ gA t ∧ gA t ≤ c) (Z : Ten J (2*i+4)) :
    b0*inner ℝ Z ((∫ t in (0)..T',retG Ss (D)ᵀ U i t) Z) ≤
      b0*inner ℝ Z ((∫ t in (0)..T,retG Ss (D)ᵀ U i t) Z)+
        12*b0*(2*i+4:ℕ)*(∫ t in T..T',gA t)*inner ℝ (prodOp (fun _ => Ss) Z) Z+
        b0*((T'-T)*(6*((2*i+4:ℕ)*((2*i+4:ℕ)*‖Sl-Ss‖*c^(2*i+4-1)*‖Z‖^2))+
          retGK i ‖(U)⁻¹‖ σ ‖Ss-Sl‖*‖Z‖^2)) := by
  have hU : (U)ᵀ=U := energy_root_symm hν hε hs
  have hc : 0 ≤ c := hσ.trans hσc
  have hint : ∀ S : Matrix J J ℝ,∀ a b : ℝ,IntervalIntegrable (fun t => retG S (D)ᵀ U i t) MeasureTheory.volume a b :=
    fun S a b => (retG_cont S (D)ᵀ U i).intervalIntegrable _ _
  have hsplit : (∫ t in (0)..T',retG Ss (D)ᵀ U i t)=(∫ t in (0)..T,retG Ss (D)ᵀ U i t)+
      ((∫ t in T..T',retG Sl (D)ᵀ U i t)+∫ t in T..T',(retG Ss (D)ᵀ U i t-retG Sl (D)ᵀ U i t)) := by
    rw [← intervalIntegral.integral_add (hint _ _ _) ((hint _ _ _).sub (hint _ _ _)),
      ← intervalIntegral.integral_add_adjacent_intervals (hint Ss 0 T) (hint Ss T T')]
    congr 1; exact intervalIntegral.integral_congr fun t _ => by simp
  -- the switch of the return weight
  have hE : ‖∫ t in T..T',(retG Ss (D)ᵀ U i t-retG Sl (D)ᵀ U i t)‖ ≤ (T'-T)*retGK i ‖(U)⁻¹‖ σ ‖Ss-Sl‖ := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a:=T) (b:=T') (C:=retGK i ‖(U)⁻¹‖ σ ‖Ss-Sl‖)
      (f:=fun t => retG Ss (D)ᵀ U i t-retG Sl (D)ᵀ U i t) fun t ht => by
        rw [Set.uIoc_of_le hTT] at ht
        have h1 : ‖flowMat (D)ᵀ t‖ ≤ 1 := by rw [flowMat_eq]; exact oneLeg_norm hU (hT.trans ht.1.le)
        exact retG_sub i le_rfl hσ hSs hSl h1
    rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ T'-T)] at this; linarith
  have hE2 : inner ℝ Z ((∫ t in T..T',(retG Ss (D)ᵀ U i t-retG Sl (D)ᵀ U i t)) Z) ≤
      (T'-T)*retGK i ‖(U)⁻¹‖ σ ‖Ss-Sl‖*‖Z‖^2 := by
    refine (real_inner_le_norm _ _).trans ?_
    have := (ContinuousLinearMap.le_opNorm _ Z).trans (mul_le_mul_of_nonneg_right hE (norm_nonneg Z))
    nlinarith [norm_nonneg Z]
  -- the local return, on the weighted legs
  have hL := retG_tail_int (Dt:=0) U hS hS2 hTT hc (hSs.trans hσc) (hSl.trans hσc) i (retG Sl (D)ᵀ U i)
    (retG_cont _ _ _ _) _ (fun t => rfl) gA hgc hA Z
  rw [real_inner_comm] at hL
  rw [hsplit,ContinuousLinearMap.add_apply,inner_add_right,ContinuousLinearMap.add_apply,inner_add_right]
  have e : 12*b0*(2*i+4:ℕ)*(∫ t in T..T',gA t)*inner ℝ (prodOp (fun _ => Ss) Z) Z=
      b0*(12*(2*i+4:ℕ)*(∫ t in T..T',gA t)*inner ℝ (prodOp (fun _ => Ss) Z) Z) := by ring
  rw [e]
  have := mul_le_mul_of_nonneg_left (add_le_add hL hE2) hb0
  nlinarith

/-- **The rise against the longer window fits in half the margin.** -/
theorem rise_window {LHS : ℝ → ℝ} {b0 gT gT' Nn Ns ξ θ j Rm Et Ew : ℝ}
    (hlev : ∀ Rise Rs Er Esw : ℝ,|Rise-Rs| ≤ Esw → Rs ≤ b0*gT+Er → LHS Rise ≤ -ξ*j*Nn+(Rm+2*(Er+Esw)))
    (htail : b0*gT' ≤ b0*gT+θ*j*Ns+Et) (hNs : Ns ≤ Nn+Ew) (hθ0 : 0 ≤ θ) (hj : 0 ≤ j) (hNn : 0 ≤ Nn)
    (hθ : 2*θ ≤ ξ/2) :
    ∀ Rise Rs Er Esw : ℝ,|Rise-Rs| ≤ Esw → Rs ≤ b0*gT'+Er →
      LHS Rise ≤ -(ξ/2)*j*Nn+((Rm+2*(Et+θ*j*Ew))+2*(Er+Esw)) := by
  intro Rise Rs Er Esw h1 h2
  have h := hlev Rise Rs (Er+(θ*j*Ns+Et)) Esw h1 (by linarith)
  have a1 : θ*j*Ns ≤ θ*j*Nn+θ*j*Ew := by
    have := mul_le_mul_of_nonneg_left hNs (mul_nonneg hθ0 hj); linarith
  have a2 : 2*θ*j*Nn ≤ ξ/2*j*Nn := by
    have := mul_le_mul_of_nonneg_right hθ (mul_nonneg hj hNn); linarith
  nlinarith

end
end SlabHeat3D
