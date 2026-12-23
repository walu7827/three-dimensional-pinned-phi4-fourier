import SlabHeat3D.M4GrShiftPer
import SlabHeat3D.BareRotation

/-!
# M4, le:gr-loc: flows needed for `T_ret`

The return operator `T_ret=6∫K(t)U(t)^*dt` (le:fixed-level) uses the adjoint `U(t)^*=S(t)`
of the open one-leg propagation, and its periodic counterpart uses the bare rotation `e^{tJ}`.
Here: uniqueness of linear flows, conjugation by an involution and transposition, giving
`(bareRotation ν t)ᵀ=perMat t` (`rot_transpose`) and `U(t)^*=RU(t)R` with `R=diag(1,-1)`
(`oneLeg_transpose`), since `RCR=C^T` for `C=((0,U),(-U,-Γ))`.
-/

namespace SlabHeat3D
open Finset Matrix FiniteMin
noncomputable section
set_option backward.isDefEq.respectTransparency false

section flow
variable {σ : Type*} [Fintype σ] [DecidableEq σ]

theorem mflow_neg_deriv (A : Matrix σ σ ℝ) {y : ℝ → σ → ℝ} {y' : σ → ℝ} {s : ℝ} (hy : HasDerivAt y y' s) :
    HasDerivAt (fun s => mflow A (-s) (y s)) (-(mflow A (-s) (A *ᵥ y s))+mflow A (-s) y') s := by
  have c := (hasDerivAt_exp_smul_const (𝕂:=ℝ) A.mulVecLin.toContinuousLinearMap (-s)).scomp s (hasDerivAt_neg s)
  have e := c.clm_apply hy
  convert e using 1
  simp only [Function.comp_def,ContinuousLinearMap.mul_apply,ContinuousLinearMap.smul_apply,
    LinearMap.coe_toContinuousLinearMap',Matrix.mulVecLin_apply,mflow]
  have hn : ∀ r : ℝ,(-r) • A.mulVecLin.toContinuousLinearMap=-(r • A.mulVecLin.toContinuousLinearMap) :=
    fun r => by ext w x; simp
  rw [hn,neg_one_smul]

/-- **Uniqueness of linear flows**: `y'=Ay`, `y(0)=v` ⇒ `y(t)=e^{tA}v`. -/
theorem mflow_unique (A : Matrix σ σ ℝ) {y : ℝ → σ → ℝ} (hy : ∀ s,HasDerivAt y (A *ᵥ y s) s) (t : ℝ) :
    y t=mflow A t (y 0) := by
  have hd : ∀ s,HasDerivAt (fun s => mflow A (-s) (y s)) 0 s := by
    intro s; convert mflow_neg_deriv A (hy s) using 1; abel
  have hc := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0
  simp only [neg_zero,mflow_zero] at hc
  rw [← hc,← mflow_add,add_neg_cancel,mflow_zero]

/-- Conjugation by an involution. -/
theorem mflow_conj (A R : Matrix σ σ ℝ) (hR : R*R=1) (t : ℝ) (v : σ → ℝ) :
    R *ᵥ mflow A t (R *ᵥ v)=mflow (R*A*R) t v := by
  have h := mflow_unique (R*A*R) (y:=fun s => R *ᵥ mflow A s (R *ᵥ v)) (fun s => by
    have := (R.mulVecLin.toContinuousLinearMap.hasFDerivAt).comp_hasDerivAt s (mflow_deriv A (R *ᵥ v) s)
    convert this using 1
    simp only [Function.comp_def,LinearMap.coe_toContinuousLinearMap',Matrix.mulVecLin_apply,mulVec_mulVec]
    rw [show R*A*R*R=R*A by rw [Matrix.mul_assoc,hR,Matrix.mul_one]]) t
  simp only [mflow_zero,mulVec_mulVec,hR,one_mulVec] at h
  exact h

theorem vdot_deriv {X Y : ℝ → σ → ℝ} {X' Y' : σ → ℝ} {s : ℝ} (hX : HasDerivAt X X' s) (hY : HasDerivAt Y Y' s) :
    HasDerivAt (fun s => X s ⬝ᵥ Y s) (X' ⬝ᵥ Y s+X s ⬝ᵥ Y') s := by
  have hXi := hasDerivAt_pi.mp hX
  have hYi := hasDerivAt_pi.mp hY
  have := HasDerivAt.fun_sum (u:=univ) fun i _ => (hXi i).mul (hYi i)
  convert this using 1
  simp only [dotProduct,← sum_add_distrib]

/-- **Transposition**: `⟨e^{tA^T}u,w⟩=⟨u,e^{tA}w⟩`. -/
theorem mflow_tr_dot (A : Matrix σ σ ℝ) (t : ℝ) (u w : σ → ℝ) :
    mflow Aᵀ t u ⬝ᵥ w=u ⬝ᵥ mflow A t w := by
  let g : ℝ → ℝ := fun s => mflow Aᵀ s u ⬝ᵥ mflow A (t-s) w
  have hd : ∀ s,HasDerivAt g 0 s := by
    intro s
    have h2 : HasDerivAt (fun s => mflow A (t-s) w) (-(A *ᵥ mflow A (t-s) w)) s := by
      have := (mflow_deriv A w (t-s)).scomp s ((hasDerivAt_id s).const_sub t)
      simpa [Function.comp_def] using this
    convert vdot_deriv (mflow_deriv Aᵀ u s) h2 using 1
    simp only [dotProduct_neg,mulVec_transpose,dotProduct_mulVec]
    ring
  have hc := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0
  simp only [g,sub_self,sub_zero,mflow_zero] at hc
  exact hc

theorem mflow_entry_tr (A : Matrix σ σ ℝ) (t : ℝ) (b c : σ) :
    mflow Aᵀ t (Pi.single c 1) b=mflow A t (Pi.single b 1) c := by
  have := mflow_tr_dot A t (Pi.single c 1) (Pi.single b 1)
  simpa [dotProduct_single,single_dotProduct] using this

end flow

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

/-- **The bare rotation is the periodic flow**: `e^{tJ}`, and `(e^{tJ})^T=perMat t`. -/
theorem rot_mflow {ν : ℝ} (hν : 0<ν) (t : ℝ) (x : J → ℝ) :
    bareRotation (n:=n) (M:=M) ν t *ᵥ x=mflow (freeDrift (bareRoot ν n M)) t x := by
  have h := mflow_unique (freeDrift (bareRoot ν n M)) (y:=fun s => bareRotation (n:=n) (M:=M) ν s *ᵥ x)
    (fun s => by
      have := bare_rotation_deriv (n:=n) (M:=M) hν x s
      simpa [bareSpin,freeDrift] using this) t
  rw [h]; simp [bare_rotation_zero hν]

theorem rot_transpose {ν : ℝ} (hν : 0<ν) (t : ℝ) :
    (bareRotation (n:=n) (M:=M) ν t)ᵀ=perMat ν n M t := by
  ext b c
  rw [transpose_apply,perMat,perGen,mflow_entry_tr]
  have := congrFun (rot_mflow (n:=n) (M:=M) hν t (Pi.single b 1)) c
  rw [← this,mulVec_single_one]; rfl

/-- `R=diag(1,-1)`. -/
def refl : Matrix J J ℝ := diagonal (Sum.elim (fun _ => 1) fun _ => -1)

theorem refl_sq : (refl (n:=n) (M:=M))*refl=1 := by
  rw [refl,diagonal_mul_diagonal,← diagonal_one]; congr 1; ext z; cases z <;> simp

theorem refl_drift {U : Matrix I I ℝ} : refl*energyDriftMatrix U*refl=(energyDriftMatrix (Uᵀ))ᵀ := by
  rw [refl,energyDriftMatrix,energyDriftMatrix,← fromBlocks_diagonal,fromBlocks_transpose]
  simp only [fromBlocks_multiply,diagonal_transpose,transpose_zero,transpose_neg,Matrix.mul_zero,Matrix.zero_mul,
    add_zero,zero_add]
  congr 1 <;> ext i j <;> simp [mul_diagonal,diagonal_mul,diagonal_apply]

/-- **`U(t)^*=RU(t)R`** for a symmetric root. -/
theorem oneLeg_transpose {U : Matrix I I ℝ} (hu : Uᵀ=U) (t : ℝ) :
    (oneLegMat U t)ᵀ=refl*oneLegMat U t*refl := by
  set C := energyDriftMatrix U
  have hC : refl*Cᵀ*refl=C := by
    have h := refl_drift (n:=n) (M:=M) (U:=U)
    rw [hu] at h
    rw [← h,Matrix.mul_assoc,Matrix.mul_assoc,refl_sq,Matrix.mul_one,← Matrix.mul_assoc,refl_sq,Matrix.one_mul]
  have hO : ∀ b c,oneLegMat U t b c=mflow Cᵀ t (Pi.single c 1) b := by
    intro b c
    have := congrFun (EulerSum.oneLeg_mulVec U t (Pi.single c 1)) b
    rw [mulVec_single_one] at this
    exact this.symm
  ext b c
  rw [transpose_apply,hO,mflow_entry_tr,← hC,← mflow_conj Cᵀ refl refl_sq t]
  simp only [refl,mul_diagonal,diagonal_mul,mulVec_diagonal,hO]
  have e : diagonal (Sum.elim (fun _ : I => (1:ℝ)) (fun _ => -1)) *ᵥ (Pi.single c (1:ℝ) : J → ℝ)=
      Sum.elim (fun _ : I => (1:ℝ)) (fun _ => -1) c • (Pi.single c (1:ℝ) : J → ℝ) := by
    ext x; rw [mulVec_diagonal]; by_cases h : x=c
    · subst h; simp
    · simp [h]
  rw [e,map_smul,Pi.smul_apply,smul_eq_mul]; ring

end

end SlabHeat3D
