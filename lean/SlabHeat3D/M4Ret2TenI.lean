import SlabHeat3D.M4Ret2Sym
import SlabHeat3D.M4RetAllS

/-!
# M4, le:dir-return, second line on the tensor: the integrated return as one-leg pairings

directional.tex, proof of le:dir-return: "the combinatorial factor six" and `Y_h=S_{≠h}^{1/2}Z`. The
integrated tensor return `∫_0^TG_t` of `zero_alloc_slab_S` paired with `Z` is
`6∑_h⟨Y_h,(∫_0^TK_t)_hY_h⟩` with `K_t` the one-leg weighted kernel of `ret2_leg`, and
`wLeg_{S}(h,W,Z)=⟨Y_h,W_hY_h⟩` for every one-leg `W` (`retG_factor`).
-/

namespace SlabHeat3D
open Finset Matrix Function Tensor FiniteMin
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {J : Type*} [Fintype J] [DecidableEq J] {j : ℕ}

/-- `X ↦ wLeg S r X Z` as a continuous linear map. -/
def wLegL (S : Matrix J J ℝ) (r : Fin j) (Z : Ten J j) : Matrix J J ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X => wLeg S r X Z
      map_add' := fun X Y => wLeg_add S r X Y Z
      map_smul' := fun c X => by simpa using wLeg_smul S r c X Z }

theorem wLeg_iint (S : Matrix J J ℝ) (r : Fin j) (Z : Ten J j) {F : ℝ → Matrix J J ℝ} (hF : Continuous F)
    (a b : ℝ) : wLeg S r (∫ t in a..b,F t) Z=∫ t in a..b,wLeg S r (F t) Z :=
  ((wLegL S r Z).intervalIntegral_comp_comm (hF.intervalIntegrable a b)).symm

/-- **The integrated tensor return**: `⟨(∫_0^TG_t)Z,Z⟩=6∑_h wLeg_S(h,∫_0^TK_t,Z)`. -/
theorem retG_iint_inner {n M : ℕ} [NeZero M] (Sw Dt : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ)
    (Ur : Matrix (Site n M) (Site n M) ℝ) (i : ℕ) (T : ℝ) (Z : Ten (SlabCoord (Site n M)) (2*i+4)) :
    inner ℝ ((∫ t in (0)..T,retG Sw Dt Ur i t) Z) Z=
      6*∑ h,wLeg Sw h (∫ t in (0)..T,kerM Ur⁻¹ (Sw*flowMat Dt t)*(flowMat Dt t)ᵀ) Z := by
  have hK : ∀ _ : Fin (2*i+4),Continuous fun t => kerM Ur⁻¹ (Sw*flowMat Dt t)*(flowMat Dt t)ᵀ := fun _ =>
    mcont_continuous (retW_mcont Ur⁻¹ Sw (fun a b => flowMat_cont Dt a b))
  have hc : Continuous fun t => retG Sw Dt Ur i t Z := (retG_cont Sw Dt Ur i).clm_apply continuous_const
  have e1 : inner ℝ ((∫ t in (0)..T,retG Sw Dt Ur i t) Z) Z=∫ t in (0)..T,inner ℝ (retG Sw Dt Ur i t Z) Z := by
    have h0 := (innerSL ℝ Z).intervalIntegral_comp_comm (hc.intervalIntegrable (μ:=MeasureTheory.volume) 0 T)
    simp only [innerSL_apply_apply] at h0
    rw [ContinuousLinearMap.intervalIntegral_apply ((retG_cont Sw Dt Ur i).intervalIntegrable 0 T),real_inner_comm,
      ← h0]
    exact intervalIntegral.integral_congr fun t _ => real_inner_comm _ _
  rw [e1]
  simp only [retG_inner,newKer_eq]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finset_sum (f:=fun h t => wLeg Sw h (kerM Ur⁻¹ (Sw*flowMat Dt t)*(flowMat Dt t)ᵀ) Z)
      fun h _ => ((wLegL Sw h Z).continuous.comp (hK h)).intervalIntegrable 0 T]
  congr 1
  exact sum_congr rfl fun h _ => (wLeg_iint Sw h Z (hK h) 0 T).symm

/-- **The factor six and `Y_h=S_{≠h}^{1/2}Z`.** -/
theorem retG_factor {n M : ℕ} [NeZero M] {Sw : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ}
    (hS : Sw.PosSemidef) (Dt : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ)
    (Ur : Matrix (Site n M) (Site n M) ℝ) (i : ℕ) (T : ℝ) (Z : Ten (SlabCoord (Site n M)) (2*i+4)) :
    ∃ Y : Fin (2*i+4) → Ten (SlabCoord (Site n M)) (2*i+4),
      (∀ h W,wLeg Sw h W Z=inner ℝ (Y h) (legOp W h (Y h))) ∧ (∀ h,‖Y h‖^2=wLeg Sw h 1 Z) ∧
      inner ℝ ((∫ t in (0)..T,retG Sw Dt Ur i t) Z) Z=
        6*∑ h,inner ℝ (Y h) (legOp (∫ t in (0)..T,kerM Ur⁻¹ (Sw*flowMat Dt t)*(flowMat Dt t)ᵀ) h (Y h)) := by
  choose Y hY hY2 using fun h => wLeg_factor hS h Z
  refine ⟨Y,hY,hY2,?_⟩
  rw [retG_iint_inner]
  simp only [hY]

end
end SlabHeat3D
