import SlabHeat3D.M4RecDeriv
import SlabHeat3D.M4RetLeg

/-!
# M4: the newest kernel is the return kernel of le:fixed-level

The kernel of `desc_rise_T` is the paper's `K(t)=∑_{p,i}b_p(a_p^TS(t)^Ta_i)^3b_i^T`
(`newKer_eq`: `newKer=kerM`), the leg propagation is `U(t)` (`flowMat_eq`), and
`K(t)U(t)^*` is the open return `returnMatrix203` of `T_ret=6∫K(t)U(t)^*dt` (`newRet_eq`).
-/

namespace SlabHeat3D
open Finset Matrix Tensor FiniteMin EulerSum

variable {n M : ℕ} [NeZero M]

theorem flowMat_eq (U : Matrix (Site n M) (Site n M) ℝ) (τ : ℝ) :
    flowMat (energyDriftMatrix U)ᵀ τ=oneLegMat U τ := rfl

theorem kerM_apply (A : Matrix (Site n M) (Site n M) ℝ) (E : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ)
    (x y : SlabCoord (Site n M)) :
    kerM A E x y=Sum.elim (fun _ => 0) (fun a => Sum.elim (fun _ => 0) (fun b => (lineM A E a b)^3) y) x := by
  unfold kerM
  erw [Matrix.mul_apply]
  simp_rw [Matrix.mul_apply]
  rcases x with x|a <;> rcases y with y|b <;> simp [momT,cubeM,pow_succ,mul_assoc,Fintype.sum_sum_type]

theorem newKer_eq (A : Matrix (Site n M) (Site n M) ℝ) (E : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) :
    Matrix.of (fun x y => newKer A E x y)=kerM A E := by
  ext x y
  rw [kerM_apply,of_apply]
  rcases x with x|a <;> rcases y with y|b
  · rfl
  · rfl
  · rfl
  · simp only [newKer,Sum.elim_inr,lineM,rowsF]
    congr 1
    erw [Matrix.mul_apply]
    simp_rw [Matrix.mul_apply,transpose_apply]
    rw [sum_comm]
    refine sum_congr rfl fun u _ => ?_
    rw [sum_mul]
    rfl

theorem newRet_eq (U : Matrix (Site n M) (Site n M) ℝ) (τ : ℝ) :
    Matrix.of (fun x y => newKer U⁻¹ (flowMat (energyDriftMatrix U)ᵀ τ) x y)*(flowMat (energyDriftMatrix U)ᵀ τ)ᵀ=
      returnMatrix203 U τ := by
  rw [newKer_eq,ret_open_eq,flowMat_eq]; rfl

/-- **The newest descent against `T_ret`'s integrand**: for symmetric `x` and `τ≥0`,
`𝖣^↓e^{τ𝖢}𝖱x=-6∑_h(K(τ)U(τ)^*)_hx-(old)+err`, `‖err‖≤6(d+1)κ(√(2τ‖x‖‖𝖢x‖)+τ‖𝖢x‖)`. -/
theorem desc_rise_ret (hn : 0<n) {U : Matrix (Site n M) (Site n M) ℝ} (hu : Uᵀ=U) (d : ℕ)
    (x : Ten (SlabCoord (Site n M)) (d+1)) (hx : SlotSymmetric x.ofLp) {τ κ : ℝ} (hτ : 0 ≤ τ) (hκ : 0 ≤ κ)
    (hK : ∀ v : SlabCoord (Site n M) → ℝ,∑ c,(∑ s,newKer U⁻¹ (flowMat (energyDriftMatrix U)ᵀ τ) c s*v s)^2 ≤
      κ^2*∑ c,v c^2) :
    ‖descL U⁻¹ d (NormedSpace.exp (τ • cSum (j:=d+3) (energyDriftMatrix U)ᵀ) (riseL U⁻¹ d x))+
        ((6:ℝ) • ∑ h,legOp (returnMatrix203 U τ) h x+
          WithLp.toLp 2 (((((d+3).factorial:ℝ)/((d+1).factorial:ℝ))*((d:ℝ)+1)^2) •
            slotSym (slotReturnColumn U⁻¹ (allFlow (flowMat (energyDriftMatrix U)ᵀ τ) (oldIns U⁻¹ x.ofLp)))))‖ ≤
      6*((d+1)*(κ*(Real.sqrt (2*‖x‖*(τ*‖cSum (energyDriftMatrix U)ᵀ x‖))+τ*‖cSum (energyDriftMatrix U)ᵀ x‖))) := by
  set Φ := flowMat (energyDriftMatrix U)ᵀ τ
  set K : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ := Matrix.of fun x y => newKer U⁻¹ Φ x y
  have h := desc_rise_T U⁻¹ (energyDriftMatrix U)ᵀ τ d x hx
  have hn' := tOp_near hn hu K hκ hK hτ x
  have eK : tOp (newKer U⁻¹ Φ) Φ x.ofLp=tOp K Φ x.ofLp := rfl
  have eR : K*Φᵀ=returnMatrix203 U τ := newRet_eq U τ
  rw [eR] at hn'
  have e : descL U⁻¹ d (NormedSpace.exp (τ • cSum (j:=d+3) (energyDriftMatrix U)ᵀ) (riseL U⁻¹ d x))+
        ((6:ℝ) • ∑ h,legOp (returnMatrix203 U τ) h x+
          WithLp.toLp 2 (((((d+3).factorial:ℝ)/((d+1).factorial:ℝ))*((d:ℝ)+1)^2) •
            slotSym (slotReturnColumn U⁻¹ (allFlow Φ (oldIns U⁻¹ x.ofLp)))))=
      -((6:ℝ) • (WithLp.toLp 2 (tOp K Φ x.ofLp)-∑ h,legOp (returnMatrix203 U τ) h x)) := by
    apply WithLp.ofLp_injective
    rw [WithLp.ofLp_add,h,eK]
    simp only [WithLp.ofLp_add,WithLp.ofLp_smul,WithLp.ofLp_neg,WithLp.ofLp_sub,smul_sub]
    abel
  rw [e,norm_neg,norm_smul]
  have : ((d+1:ℕ):ℝ)=(d:ℝ)+1 := by push_cast; ring
  rw [Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 6)]
  gcongr
  convert hn' using 2
  simp

end SlabHeat3D
