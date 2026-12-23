import SlabHeat3D.M4NewestPerm
import SlabHeat3D.M4RiseAdj

/-!
# M4: the descent of a propagated rise (le:gr-identities, second line)

growing.tex, le:gr-identities: `nε𝖣^↓Z_{i,l}=-b_0(T_ret)_{[j_{i-1}]}Z_{i-1,l}` with
`𝖣^↓=-𝖱^*`; the proof: "a descent of three new legs has symmetry factor six and gives
`T_ret`". On real tensors: `𝖱^*` is `-(d+1)Sym∘Ret∘Sym` (`adj_rise_apply`), `e^{τ𝖢}` is
`U(τ)^{⊗}` (`exp_cSum`), and for a symmetric `x`
`𝖱^*e^{τ𝖢}𝖱x=(d+1)²[6d!/(d+3)!·Sym(K(τ)_{head}U(τ)^{⊗d}x)+Sym Ret U^{⊗}(old)]`
(`descent_rise`), with `K(τ)` the momentum block `(a_{i'}·U(τ)a_i)³` (`newKer`).
-/

namespace SlabHeat3D
open Finset Tensor
open scoped InnerProductSpace
variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "J" => SlabCoord I

/-- **`𝖱^*=-(d+1)Sym∘Ret∘Sym`** on real tensors. -/
theorem adj_rise_apply (A : Matrix I I ℝ) (d : ℕ) (b : Ten J (d+3)) :
    (ContinuousLinearMap.adjoint (riseL A d) b).ofLp=
      (-((d:ℝ)+1)) • slotSym (slotReturnColumn A (slotSym b.ofLp)) := by
  set w : Ten J (d+1) := WithLp.toLp 2 ((-((d:ℝ)+1)) • slotSym (slotReturnColumn A (slotSym b.ofLp)))
  suffices h : ContinuousLinearMap.adjoint (riseL A d) b=w by rw [h]
  refine ext_inner_left ℝ fun x => ?_
  rw [ContinuousLinearMap.adjoint_inner_right]
  have e : riseL A d x=WithLp.toLp 2 (slotRaise A x.ofLp) := rfl
  rw [e,show b=WithLp.toLp 2 b.ofLp from rfl,inner_toLp,show x=WithLp.toLp 2 x.ofLp from rfl,inner_toLp]
  have : slotPair (slotRaise A x.ofLp) b.ofLp=
      -((d:ℝ)+1)*slotPair (slotSym (slotInsert A (slotSym x.ofLp))) b.ofLp := by
    simp only [slotPair,slotRaise,mul_sum,mul_assoc]
  change slotPair _ _=∑ t,x.ofLp t*((-((d:ℝ)+1)) • slotSym (slotReturnColumn A (slotSym b.ofLp))) t
  rw [this,pair_sym_sym,slot_insert_adjoint,pair_sym_sym]
  simp only [slotPair,Pi.smul_apply,smul_eq_mul,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

/-- **The descent of a propagated rise of a symmetric tensor.** -/
theorem descent_rise (A : Matrix I I ℝ) (M : Matrix J J ℝ) (τ : ℝ) (d : ℕ) (x : Ten J (d+1))
    (hx : SlotSymmetric x.ofLp) :
    (ContinuousLinearMap.adjoint (riseL A d) (NormedSpace.exp (τ • cSum (j:=d+3) M) (riseL A d x))).ofLp=
      ((d:ℝ)+1)^2 • ((((6*d.factorial:ℕ):ℝ)/((d+3).factorial:ℝ)) •
        slotSym (fun t => ∑ y,newKer A (FiniteMin.flowMat M τ) (t 0) y*
          tailFlow (FiniteMin.flowMat M τ) x.ofLp (slotCons y (slotTail t)))+
        slotSym (slotReturnColumn A (allFlow (FiniteMin.flowMat M τ) (oldIns A x.ofLp)))) := by
  rw [adj_rise_apply,exp_cSum]
  have e : (riseL A d x).ofLp=(-((d:ℝ)+1)) • slotSym (slotInsert A x.ofLp) := by
    funext t
    show slotRaise A x.ofLp t=_
    simp only [slotRaise,slot_sym_fixed hx,Pi.smul_apply,smul_eq_mul]
  rw [e,← descent_split A _ hx]
  change (-((d:ℝ)+1)) • slotSym (slotReturnColumn A (slotSym (allFlow (FiniteMin.flowMat M τ)
    ((-((d:ℝ)+1)) • slotSym (slotInsert A x.ofLp)))))=_
  rw [flow_smul,sym_smul,ret_smul,sym_smul,smul_smul]
  congr 1; ring

end SlabHeat3D
