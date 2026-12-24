import SlabHeat3D.M4RetKernels
import SlabHeat3D.M4DescAll

/-!
# M4: le:dir-return, second line, the weighted descent

directional.tex, proof of le:dir-return: "Every output leg now carries a factor `S` ... the completed
kernel is the one-leg matrix `T_ret` in which the entrywise cube is replaced by `(a_l^*SU(t')a_p)^3`."
Algebraically: for any one-leg matrix `Φ` (here `Φ=SU(t')`), the descent of `Φ^{⊗}` applied to a rise
of a symmetric tensor is `-6𝖳(Φ)` with head kernel `(a_{i'}·Φa_i)^3` plus the old part
(`desc_rise_gen`), exactly as for `Φ=U(t')` (`desc_rise_T`); and `S^{⊗}e^{τ𝖢}=(SU(τ))^{⊗}`
(`prodOp_exp`).
-/

namespace SlabHeat3D
open Finset Function Tensor
variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "J" => SlabCoord I

/-- **The descent of `Φ^{⊗}` on a rise.** -/
theorem descent_rise_gen (A : Matrix I I ℝ) (Φ : Matrix J J ℝ) (d : ℕ) (x : Ten J (d+1))
    (hx : SlotSymmetric x.ofLp) :
    (ContinuousLinearMap.adjoint (riseL A d) (prodOp (fun _ => Φ) (riseL A d x))).ofLp=
      ((d:ℝ)+1)^2 • ((((6*d.factorial:ℕ):ℝ)/((d+3).factorial:ℝ)) •
        slotSym (fun t => ∑ y,newKer A Φ (t 0) y*tailFlow Φ x.ofLp (slotCons y (slotTail t)))+
        slotSym (slotReturnColumn A (allFlow Φ (oldIns A x.ofLp)))) := by
  rw [adj_rise_apply]
  have e : (riseL A d x).ofLp=(-((d:ℝ)+1)) • slotSym (slotInsert A x.ofLp) := by
    funext t
    show slotRaise A x.ofLp t=_
    simp only [slotRaise,slot_sym_fixed hx,Pi.smul_apply,smul_eq_mul]
  have e2 : (prodOp (fun _ => Φ) (riseL A d x)).ofLp=allFlow Φ (riseL A d x).ofLp := rfl
  rw [e2,e,← descent_split A _ hx]
  rw [flow_smul,sym_smul,ret_smul,sym_smul,smul_smul]
  congr 1; ring

/-- **The weighted newest descent is `-6𝖳(Φ)`.** -/
theorem desc_rise_gen (A : Matrix I I ℝ) (Φ : Matrix J J ℝ) (d : ℕ) (x : Ten J (d+1))
    (hx : SlotSymmetric x.ofLp) :
    (descL A d (prodOp (fun _ => Φ) (riseL A d x))).ofLp=
      -((6:ℝ) • tOp (newKer A Φ) Φ x.ofLp+
        ((((d+3).factorial:ℝ)/((d+1).factorial:ℝ))*((d:ℝ)+1)^2) •
          slotSym (slotReturnColumn A (allFlow Φ (oldIns A x.ofLp)))) := by
  have h := descent_rise_gen A Φ d x hx
  rw [head_genFlow,sym_head _ _ hx] at h
  simp only [descL,ContinuousLinearMap.smul_apply,WithLp.ofLp_smul,h]
  have f1 : ((d+3).factorial:ℝ)=((d:ℝ)+3)*((d:ℝ)+2)*((d+1).factorial:ℝ) := by
    rw [show d+3=(d+1)+1+1 from rfl,Nat.factorial_succ,Nat.factorial_succ]; push_cast; ring
  have f2 : ((d+1).factorial:ℝ)=((d:ℝ)+1)*(d.factorial:ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have p0 : (0:ℝ)<(d:ℝ)+1 := by positivity
  have p1 : (0:ℝ)<(d.factorial:ℝ) := by exact_mod_cast d.factorial_pos
  rw [smul_add,smul_smul,smul_smul,smul_add,smul_smul,smul_smul,neg_add]
  congr 1
  · rw [← neg_smul]; congr 1
    push_cast
    rw [f1,f2]; field_simp
  · rw [← neg_smul]; congr 1; ring

/-- `S^{⊗}e^{τ𝖢}=(SU(τ))^{⊗}`. -/
theorem prodOp_exp (S M : Matrix J J ℝ) (τ : ℝ) {j : ℕ} (W : Ten J j) :
    prodOp (fun _ => S) (NormedSpace.exp (τ • cSum (j:=j) M) W)=prodOp (fun _ => S*FiniteMin.flowMat M τ) W := by
  have e : NormedSpace.exp (τ • cSum (j:=j) M) W=prodOp (fun _ => FiniteMin.flowMat M τ) W := by
    ext a; rw [exp_cSum]; rfl
  rw [e,← ContinuousLinearMap.comp_apply,prodOp_comp]

/-- **The weights of the old legs come out**: `𝖳(K,SΦ)=∑_hS_{≠h}(K_hΦ^{⊗}_{≠h})`, the head kernel `K`
staying on leg `h`. -/
theorem tOp_weight {m : ℕ} (K S Φ : Matrix J J ℝ) (X : Ten J m) :
    WithLp.toLp 2 (tOp K (S*Φ) X.ofLp)=∑ h,prodOp (update (fun _ => S) h 1) (prodOp (update (fun _ => Φ) h K) X) := by
  have e : ∀ h : Fin m,prodOp (update (fun _ => S) h 1) (prodOp (update (fun _ => Φ) h K) X)=
      prodOp (update (fun _ => S*Φ) h K) X := by
    intro h
    rw [← ContinuousLinearMap.comp_apply,prodOp_comp]
    congr 2
    funext r
    by_cases hr : r=h
    · subst hr; simp
    · simp [update_of_ne hr]
  simp_rw [e]
  ext t
  simp only [tOp]
  rw [WithLp.ofLp_sum,Finset.sum_apply]
  rfl

end SlabHeat3D
