import SlabHeat3D.M4RiseTail
import SlabHeat3D.M4ReadOneSlab

/-!
# M4, le:dir-return: the kernel tail of a local weight is small

The input `g_A` of `ret_window`: the marked-leg kernel `A_t=K_{S_l}(t)U(t)^*` of a local weight is
bounded by the profile `kerG` of `ker_decay_S` (`kerA_le`, since `‖U(t)^*‖\le1`), and
`∫_T^{T'}(1+t)^{-14/13}\le13(1+T)^{-1/13}` (`markDecay_tail_le`), so
`∫_T^{T'}g_A\le13Lc_{mix}a^4σ^2(1+T)^{-1/13}` (`kerG_tail_le`), with no `n`, `j` dependence.
-/

namespace SlabHeat3D
open Matrix Finset Function FiniteMin Tensor EulerSum
open scoped BigOperators Matrix Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false

theorem markDecay_tail_le {T T' : ℝ} (hT : 0 ≤ T) (hTT : T ≤ T') :
    ∫ t in T..T',(1+|t|)^(-((14:ℝ)/13)) ≤ 13*(1+T)^(-((1:ℝ)/13)) := by
  rw [intervalIntegral.integral_congr (g:=fun t => (1+t)^(-((14:ℝ)/13))) fun t ht => by
    rw [Set.uIcc_of_le hTT] at ht; simp only [abs_of_nonneg (hT.trans ht.1)]]
  rw [intervalIntegral.integral_comp_add_left (fun x => x^(-((14:ℝ)/13))) 1,
    integral_rpow (Or.inr ⟨by norm_num,by
      rw [Set.uIcc_of_le (by linarith)]; intro h; linarith [h.1]⟩)]
  have h1 : (0:ℝ) ≤ (1+T')^(-((14:ℝ)/13)+1) := Real.rpow_nonneg (by linarith) _
  have e : -((14:ℝ)/13)+1=-((1:ℝ)/13) := by norm_num
  rw [e] at h1 ⊢
  have e2 : ((1+T')^(-((1:ℝ)/13))-(1+T)^(-((1:ℝ)/13)))/(-((1:ℝ)/13))=
      13*(1+T)^(-((1:ℝ)/13))-13*(1+T')^(-((1:ℝ)/13)) := by field_simp; ring
  rw [show (1:ℝ)+T'=T'+1 by ring,show (1:ℝ)+T=T+1 by ring] at *
  rw [e2]; linarith

theorem kerG_tail_le {L mc a σ T T' : ℝ} (hL : 0 ≤ L) (hmc : 0 ≤ mc) (hT : 0 ≤ T) (hTT : T ≤ T') :
    ∫ t in T..T',kerG L mc a σ t ≤ L*mc*(a^4*σ^2)*(13*(1+T)^(-((1:ℝ)/13))) := by
  have e : (fun t => kerG L mc a σ t)=fun t => (L*mc*(a^4*σ^2))*(1+|t|)^(-((14:ℝ)/13)) := by
    funext t; unfold kerG; ring
  rw [e,intervalIntegral.integral_const_mul]
  exact mul_le_mul_of_nonneg_left (markDecay_tail_le hT hTT) (by positivity)

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
variable {ν ε : ℝ} (hν : 0<ν) (hε : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one hε hs
local notation "D" => energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs)

/-- **The marked-leg kernel of a local weight.** -/
theorem kerA_le {C Tst : ℝ} (hc : 0<C)
    (decay : ∀ u ∈ Set.Icc (0:ℝ) Tst,positionMaximum U U⁻¹ u≤C*(1+u)^(-((7:ℝ)/6)))
    {Sl : Matrix J J ℝ} {σ Cs μs : ℝ} (hσ : 0 ≤ σ) (hSl : ‖Sl‖ ≤ σ) (hCs : 0 ≤ Cs) (hμs : 0<μs)
    (hSloc : ∀ i q l,|physCoef U (Slᵀ *ᵥ energyPositionRow (U)⁻¹ i) q l| ≤ Cs*Real.exp (-(μs*slabDistance i l)))
    {t : ℝ} (ht : 0 ≤ t) (htT : t ≤ Tst) :
    ‖(Matrix.of fun x y => newKer (U)⁻¹ (Sl*flowMat (D)ᵀ t) x y : Matrix J J ℝ)*(flowMat (D)ᵀ t)ᵀ‖ ≤
      kerG (2*(Cs*(2*(1+1/μs))^3)) (mixedCost44 ν C) ‖(U)⁻¹‖ σ t := by
  have hU : (U)ᵀ=U := energy_root_symm hν hε hs
  have h1 : ‖(flowMat (D)ᵀ t)ᵀ‖ ≤ 1 := by
    rw [transpose_norm192,flowMat_eq]; exact oneLeg_norm hU ht
  refine (Matrix.l2_opNorm_mul _ _).trans ?_
  have h2 := ker_decay_S hν hε hs hc decay hσ hSl hCs hμs hSloc ht htT
  calc _ ≤ ‖(Matrix.of fun x y => newKer (U)⁻¹ (Sl*flowMat (D)ᵀ t) x y : Matrix J J ℝ)‖*1 :=
        mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
    _ ≤ _ := by rw [mul_one]; exact h2

end
end SlabHeat3D
