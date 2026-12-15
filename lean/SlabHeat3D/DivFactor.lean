import SlabHeat3D.FinBanded
import SlabHeat3D.SymbolCalculus
import SlabHeat3D.Bonded.ModeEps

/-! # M3, Lemma st-spec: `G_x(P)` and `W_θ=G_x(P)^{-1}V`

Paper (proof of Lemma st-spec): "For `x=-2cosθ` let
`G_x(z)=(h(z)-h(x))/(z-x)` … `G_x(P)^{-1}-I` and its first
`θ`-derivative are `O(ε)` and exponentially banded … Thus `Hy=h(x)y` is
equivalent to `(P-x)y=-εW_θ y`, `W_θ=G_x(P)^{-1}V`."

Here `h(z)=a+z+εf(z)` with `f(P)` the reflected periodization `R_c` of
an even kernel `c`. With `Q_θ` the reflected periodization of the
divided-difference kernel, `Q_θ(P-x)=R_c-F(θ)` (`divKernel_factor`), so
`G_x(P)=1+εQ_θ`. `Q_θ` is banded uniformly in `θ` and `θ`-Lipschitz
(`reflMat_fbanded`), hence `G_x(P)^{-1}-1` is `O(ε)` and banded
(`inv_banded`), and so is its `θ`-difference (`Ginv_lip`). For an
end-bounded `V`, `W_θ` is end-bounded and `θ`-Lipschitz in end form.
-/

namespace SlabHeat3D
open Finset Real Matrix
noncomputable section

variable {N : ℕ}

theorem reflMat_cosVec [NeZero N] {c : ℤ → ℝ} (hc : Summable (fun m => |c m|)) (heven : ∀ m,c (-m)=c m)
    (k : Fin N) : reflMat c N *ᵥ cosVec N k=symbolOf c (cosAngle N k) • cosVec N k := by
  funext i
  exact reflMat_eigen hc heven (cosAngle_eq k) i

theorem path_cosVec [NeZero N] (k : Fin N) : pathMatrix N *ᵥ cosVec N k=pathEig N k • cosVec N k := by
  have := (path_hasEigenvector (N:=N) k).apply_eq_smul
  rwa [toLin'_apply] at this

variable {c : ℤ → ℝ} {K s : ℝ} (hs : 0<s) (hK : 0 ≤ K) (hdec : ∀ m,|c m| ≤ K*Real.exp (-s*|(m:ℝ)|))
  (heven : ∀ m,c (-m)=c m)

include hs hK hdec heven in
/-- **`G_x(P)=1+εQ_θ`**: `Q_θ(P-x)=R_c-F(θ)` with `x=-2cosθ`. -/
theorem divKernel_factor [NeZero N] (θ : ℝ) :
    reflMat (divKernel c θ) N*(pathMatrix N-(-2*cos θ) • (1 : Matrix (Fin N) (Fin N) ℝ))=
      reflMat c N-symbolOf c θ • (1 : Matrix (Fin N) (Fin N) ℝ) := by
  have hcs : Summable (fun m => |c m|) :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hdec ((summable_exp_abs hs).mul_left _)
  have hd := divKernel_summable hs hK hdec θ
  have hde : ∀ m,divKernel c θ (-m)=divKernel c θ m := divKernel_even θ
  apply Matrix.toLin'.injective
  refine LinearMap.ext_on_range (cosVec_span (N:=N)) fun k => ?_
  simp only [toLin'_apply]
  rw [← Matrix.mulVec_mulVec,Matrix.sub_mulVec,Matrix.sub_mulVec,path_cosVec,Matrix.smul_mulVec,
    Matrix.one_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,reflMat_cosVec hcs heven,← sub_smul,
    Matrix.mulVec_smul,reflMat_cosVec hd hde,smul_smul,← sub_smul]
  congr 1
  have := symbol_divKernel hs hK hdec θ (cosAngle N k)
  unfold pathEig
  linear_combination this

theorem fbanded_of_end [NeZero N] {c : ℤ → ℝ} {σ D : ℝ} (hσ : 0<σ) (hD : 0 ≤ D)
    (hdec : ∀ m,|c m| ≤ D*Real.exp (-σ*|(m:ℝ)|)) :
    FBanded (reflMat c N) (D+4*D*Real.exp σ*geomZ σ) σ := by
  intro i j
  have e := reflMat_end hσ hD hdec i j
  have hi : ((i:ℕ):ℝ)+1 ≤ N := by exact_mod_cast i.isLt
  have hj : ((j:ℕ):ℝ)+1 ≤ N := by exact_mod_cast j.isLt
  have i0 : (0:ℝ) ≤ (i:ℕ) := Nat.cast_nonneg _
  have j0 : (0:ℝ) ≤ (j:ℕ) := Nat.cast_nonneg _
  have f1 : Real.exp (-σ*(((i:ℕ):ℝ)+(j:ℕ))) ≤ Real.exp (-σ*fd i j) := by
    refine Real.exp_le_exp.2 ?_
    have : fd i j ≤ ((i:ℕ):ℝ)+(j:ℕ) := by unfold fd; rw [abs_le]; constructor <;> linarith
    nlinarith
  have f2 : Real.exp (-σ*(2*((N:ℝ)-1)-(i:ℕ)-(j:ℕ))) ≤ Real.exp (-σ*fd i j) := by
    refine Real.exp_le_exp.2 ?_
    have : fd i j ≤ 2*((N:ℝ)-1)-(i:ℕ)-(j:ℕ) := by unfold fd; rw [abs_le]; constructor <;> linarith
    nlinarith
  have c0 : |c ((i:ℤ)-j)| ≤ D*Real.exp (-σ*fd i j) := by
    have := hdec ((i:ℤ)-j)
    convert this using 3; unfold fd; push_cast; rfl
  have Z0 := geomZ_nonneg σ
  calc |reflMat c N i j| ≤ |reflMat c N i j-c ((i:ℤ)-j)|+|c ((i:ℤ)-j)| := by
        have := abs_add_le (reflMat c N i j-c ((i:ℤ)-j)) (c ((i:ℤ)-j)); rwa [sub_add_cancel] at this
    _ ≤ 2*D*Real.exp σ*geomZ σ*(Real.exp (-σ*fd i j)+Real.exp (-σ*fd i j))+D*Real.exp (-σ*fd i j) := by
        gcongr
        exact e.trans (mul_le_mul_of_nonneg_left (add_le_add f1 f2) (by positivity))
    _ = _ := by ring

/-- The banded constant of `Q_θ`. -/
def qConst (K s : ℝ) : ℝ :=
  2*K/s*geomZ (s/4)+4*(2*K/s*geomZ (s/4))*Real.exp (s/4)*geomZ (s/4)
/-- The `θ`-Lipschitz banded constant of `Q_θ`. -/
def qLipConst (K s : ℝ) : ℝ :=
  16*K/s^2*geomZ (s/4)+4*(16*K/s^2*geomZ (s/4))*Real.exp (s/4)*geomZ (s/4)

theorem qConst_nonneg (hs : 0<s) (hK : 0 ≤ K) : 0 ≤ qConst K s := by
  unfold qConst; have := geomZ_nonneg (s/4); positivity
theorem qLipConst_nonneg (hs : 0<s) (hK : 0 ≤ K) : 0 ≤ qLipConst K s := by
  unfold qLipConst; have := geomZ_nonneg (s/4); positivity

include hs hK hdec in
theorem q_fbanded [NeZero N] (θ : ℝ) : FBanded (reflMat (divKernel c θ) N) (qConst K s) (s/4) :=
  fbanded_of_end (by positivity) (by have := geomZ_nonneg (s/4); positivity) (divKernel_abs hs hK hdec θ)

include hs hK hdec in
theorem q_lip [NeZero N] (θ θ' : ℝ) :
    FBanded (reflMat (divKernel c θ) N-reflMat (divKernel c θ') N) (qLipConst K s*|θ-θ'|) (s/4) := by
  rw [← Bonded.reflMat_sub (divKernel_summable hs hK hdec θ) (divKernel_summable hs hK hdec θ') N]
  have Z := geomZ_nonneg (s/4)
  have h := fbanded_of_end (N:=N) (c:=divKernel c θ-divKernel c θ') (by positivity : 0<s/4)
    (D:=16*K/s^2*geomZ (s/4)*|θ-θ'|) (by positivity) fun m => by
      have := divKernel_lip hs hK hdec θ θ' m
      simp only [Pi.sub_apply]; linarith [this]
  refine h.mono (le_of_eq ?_) le_rfl
  unfold qLipConst; ring

/-- `G_x(P)^{-1}=(1+εQ_θ)^{-1}`. -/
def gInv (c : ℤ → ℝ) (N : ℕ) (ε θ : ℝ) : Matrix (Fin N) (Fin N) ℝ := (1+ε • reflMat (divKernel c θ) N)⁻¹

include hs hK hdec in
theorem gInv_spec [NeZero N] {ε : ℝ} (hsm : |ε| * (qConst K s*geomZ (s/8)) ≤ 1/2) (θ : ℝ) :
    IsUnit (1+ε • reflMat (divKernel c θ) N).det ∧
      FBanded (gInv c N ε θ-1) (2*(|ε| * (qConst K s*geomZ (s/8)))) (s/8) ∧
      FBanded (gInv c N ε θ) 2 (s/8) := by
  have h := inv_banded (q_fbanded hs hK hdec (N:=N) θ) (by positivity) (qConst_nonneg hs hK)
    (ε:=ε) (by rw [show s/4/2=s/8 by ring]; exact hsm)
  rw [show s/4/2=s/8 by ring] at h
  refine ⟨h.1,h.2,?_⟩
  have := (h.2.add (fbanded_one (t:=s/8)))
  rw [sub_add_cancel] at this
  exact this.mono (by linarith) le_rfl

include hs hK hdec in
/-- **`G_x(P)^{-1}` is `θ`-Lipschitz in banded form.** -/
theorem gInv_lip [NeZero N] {ε : ℝ} (hsm : |ε| * (qConst K s*geomZ (s/8)) ≤ 1/2) (θ θ' : ℝ) :
    FBanded (gInv c N ε θ-gInv c N ε θ')
      (|ε| * (2*(qLipConst K s*|θ-θ'|)*geomZ (s/16)*2*geomZ (s/32))) (s/32) := by
  obtain ⟨u1,-,b1⟩ := gInv_spec hs hK hdec (N:=N) hsm θ
  obtain ⟨u2,-,b2⟩ := gInv_spec hs hK hdec (N:=N) hsm θ'
  set G1 := 1+ε • reflMat (divKernel c θ) N
  set G2 := 1+ε • reflMat (divKernel c θ') N
  have e : gInv c N ε θ-gInv c N ε θ'=ε • (gInv c N ε θ*(reflMat (divKernel c θ') N-reflMat (divKernel c θ) N)*
      gInv c N ε θ') := by
    have i1 : G1⁻¹*G1=1 := Matrix.nonsing_inv_mul _ u1
    have i2 : G2*G2⁻¹=1 := Matrix.mul_nonsing_inv _ u2
    have : G1⁻¹*(G2-G1)*G2⁻¹=G1⁻¹-G2⁻¹ := by
      rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc,i2,Matrix.mul_one,i1,Matrix.one_mul]
    unfold gInv
    rw [← this]
    simp only [G1,G2,add_sub_add_left_eq_sub,← smul_sub,Matrix.mul_smul,Matrix.smul_mul]
  rw [e]
  have L0 := qLipConst_nonneg hs hK
  have ql := (q_lip hs hK hdec (N:=N) θ' θ).mono le_rfl (by linarith : s/8 ≤ s/4)
  rw [abs_sub_comm θ' θ] at ql
  have p1 := b1.mul ql (by positivity) (by norm_num) (by positivity)
  rw [show s/8/2=s/16 by ring] at p1
  have p2 := p1.mul (b2.mono le_rfl (by linarith)) (by positivity)
    (by have := geomZ_nonneg (s/16); positivity) (by norm_num)
  rw [show s/16/2=s/32 by ring] at p2
  have := p2.smul ε
  exact this.mono (le_of_eq (by ring)) le_rfl

/-- `W_θ=G_x(P)^{-1}V`. -/
def wMat (c : ℤ → ℝ) (N : ℕ) (ε θ : ℝ) (V : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  gInv c N ε θ*V

/-- **`Hy=h(x)y` iff `(P-x)y=-εW_θ y`**, for `H=a+P+εR_c+εV`,
`h(x)=a+x+εF(θ)`, `x=-2cosθ`. -/
theorem eigen_iff [NeZero N] (hs : 0<s) (hK : 0 ≤ K) (hdec : ∀ m,|c m| ≤ K*Real.exp (-s*|(m:ℝ)|))
    (heven : ∀ m,c (-m)=c m) {ε a : ℝ} (θ : ℝ) (hu : IsUnit (1+ε • reflMat (divKernel c θ) N).det)
    (V : Matrix (Fin N) (Fin N) ℝ) (y : Fin N → ℝ) :
    (a • (1 : Matrix (Fin N) (Fin N) ℝ)+pathMatrix N+ε • reflMat c N+ε • V) *ᵥ y=
        (a+(-2*cos θ)+ε*symbolOf c θ) • y ↔
      (pathMatrix N-(-2*cos θ) • (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ y=-(ε • (wMat c N ε θ V *ᵥ y)) := by
  set G := 1+ε • reflMat (divKernel c θ) N
  set D := pathMatrix N-(-2*cos θ) • (1 : Matrix (Fin N) (Fin N) ℝ)
  have hf := divKernel_factor hs hK hdec heven (N:=N) θ
  have key : (a • (1 : Matrix (Fin N) (Fin N) ℝ)+pathMatrix N+ε • reflMat c N+ε • V)-
      (a+(-2*cos θ)+ε*symbolOf c θ) • (1 : Matrix (Fin N) (Fin N) ℝ)=G*D+ε • V := by
    simp only [G,D,Matrix.add_mul,Matrix.one_mul,Matrix.smul_mul,hf,add_smul,smul_sub,smul_smul]
    abel
  have i1 : G⁻¹*G=1 := Matrix.nonsing_inv_mul _ hu
  have i2 : G*G⁻¹=1 := Matrix.mul_nonsing_inv _ hu
  have step : ((a • (1 : Matrix (Fin N) (Fin N) ℝ)+pathMatrix N+ε • reflMat c N+ε • V) *ᵥ y=
        (a+(-2*cos θ)+ε*symbolOf c θ) • y) ↔ (G*D+ε • V) *ᵥ y=0 := by
    rw [← key,Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,sub_eq_zero]
  rw [step]
  unfold wMat gInv
  constructor
  · intro h
    have := congrArg (fun v => G⁻¹ *ᵥ v) h
    simp only [Matrix.add_mulVec,Matrix.mulVec_add,Matrix.mulVec_zero,← Matrix.mulVec_mulVec,
      Matrix.smul_mulVec,Matrix.mulVec_smul] at this
    rw [Matrix.mulVec_mulVec,i1,Matrix.one_mulVec] at this
    rw [← Matrix.mulVec_mulVec]
    exact eq_neg_of_add_eq_zero_left this
  · intro h
    have gg (w : Fin N → ℝ) : G *ᵥ (G⁻¹ *ᵥ w)=w := by rw [Matrix.mulVec_mulVec,i2,Matrix.one_mulVec]
    rw [Matrix.add_mulVec,← Matrix.mulVec_mulVec,h,Matrix.mulVec_neg,Matrix.mulVec_smul,
      ← Matrix.mulVec_mulVec,gg,Matrix.smul_mulVec,neg_add_cancel]

end
end SlabHeat3D
