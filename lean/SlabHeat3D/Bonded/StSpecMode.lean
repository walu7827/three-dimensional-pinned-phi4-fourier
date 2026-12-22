import SlabHeat3D.Bonded.ModeZero
import SlabHeat3D.WSplit

/-! # M3, Lemma st-spec in a real mode: the inputs `W^L`

Paper (proof of Lemma st-spec): "Thus `Hy=h(x)y` is equivalent to
`(P-x)y=-εW_θ y`, `W_θ=G_x(P)^{-1}V=V^{(0)}+O_end(ε)`, also for the first
`θ`-derivative of the remainder. `W_θ` is mirror symmetric; split it
exactly as `W^L+W^R` … Then `|W^L_{ij}|≤Ce^{-s(i+j)}`, its zeroth order is
nonnegative, and its first diagonal entry is bounded below by
Lemma st-symbol."

At `ν=g=1`, in the real mode `k`: `H_k=a_k+P+εR_c+εV_k` with `R_c` the
reflected periodization of the column kernel `c` and `V_k=modeV(ε)`
(`stiffness_mode_H`); `V_k` is end-bounded (`modeV_end`) and mirror
symmetric (`modeV_mirror`). `W_θ=(1+εQ_θ)^{-1}V_k` is end-bounded,
`θ`-Lipschitz in end form and mirror symmetric; its left share
`W^L_θ` satisfies the one-sided bounds and `ΣW^L_0≥2c_0`, `c_0=3/968`,
for small `ε` (`modeWL_spec`).
-/

namespace SlabHeat3D.Bonded
open Finset Real Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {M : ℕ} [NeZero M]

theorem realBlock_mirror {n : ℕ} {A : Matrix (Site n M) (Site n M) ℝ}
    (hA : ∀ i k,A (normalMirror i) (normalMirror k)=A i k) (k : Face M) (l j : Fin (n+1)) :
    realBlock A k (Fin.rev l) (Fin.rev j)=realBlock A k l j := by
  unfold realBlock modeBlock
  congr 1
  refine sum_congr rfl fun y _ => ?_
  have := hA (l,0) (j,y)
  simp only [normalMirror_apply] at this
  rw [this]

/-- The column kernel rate `s=a/48`, `a=slabDecayRate 1 1`. -/
def sK : ℝ := slabDecayRate 1 1/48
/-- The end rate `σ=a/3072` of Lemma st-symbol. -/
def sE : ℝ := slabDecayRate 1 1/3072

theorem sK_pos : 0<sK := by unfold sK; have := slab_decay_pos (ν:=1) (g:=1) one_pos zero_le_one; positivity
theorem sE_pos : 0<sE := by unfold sE; have := slab_decay_pos (ν:=1) (g:=1) one_pos zero_le_one; positivity
theorem sE_le : sE ≤ sK/32 := by
  unfold sE sK; have := slab_decay_pos (ν:=1) (g:=1) one_pos zero_le_one; linarith

theorem sE_le_log2 : sE ≤ Real.log 2 := by
  unfold sE slabDecayRate
  have h1 : Real.log (1+1^2/(1+6*1)) ≤ Real.log 2 := Real.log_le_log (by norm_num) (by norm_num)
  have h0 : 0 ≤ Real.log (1+(1:ℝ)^2/(1+6*1)) := Real.log_nonneg (by norm_num)
  linarith

theorem hdecK {ε : ℝ} (he : 0 ≤ ε) (hsm : ε*n3W 1 1 ≤ 1/2) (k : Face M) (m : ℤ) :
    |modeKernel M 1 1 ε k m| ≤ modeKernelConst 1 1*Real.exp (-sK*|(m:ℝ)|) := by
  have := modeKernel_decay one_pos zero_le_one he hsm k m
  unfold sK; exact this

theorem modeKernelConst_nonneg' : 0 ≤ modeKernelConst 1 1 := by
  unfold modeKernelConst; have := kappaConst_nonneg (ν:=1) (g:=1) one_pos zero_le_one
  have := slab_decay_pos (ν:=1) (g:=1) one_pos zero_le_one; positivity

/-- **`H_k=a_k+P+εR_c+εV_k`.** -/
theorem stiffness_mode_H {ε : ℝ} (he : 0 ≤ ε) (hsm : ε*n3W 1 1 ≤ 1/2) (n : ℕ) (k : Face M) :
    realBlock (exactStiffness n M 1 1 ε) k=
      modeA k • (1 : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)+pathMatrix (n+1)+
        ε • reflMat (modeKernel M 1 1 ε k) (n+1)+ε • modeV n M 1 1 ε k := by
  rw [(stiffness_mode_symbol one_pos zero_le_one he hsm k).1,modeMat_one,
    reflMat_modeSymbol one_pos zero_le_one he hsm k]

theorem modeV_mirror {ε : ℝ} (he : 0 ≤ ε) (hsm : ε*n3W 1 1 ≤ 1/2) (n : ℕ) (k : Face M) (i j : Fin (n+1)) :
    modeV n M 1 1 ε k (Fin.rev i) (Fin.rev j)=modeV n M 1 1 ε k i j := by
  unfold modeV
  rw [← reflMat_modeSymbol one_pos zero_le_one he hsm k]
  simp only [Matrix.sub_apply]
  rw [realBlock_mirror (fun i k => n3Stiff_mirror one_pos zero_le_one he i k),
    reflMat_mirror (modeKernel_summable one_pos zero_le_one he hsm k) (modeKernel_even one_pos zero_le_one he hsm k)]

/-- The end constant of `V^{(0)}`. -/
def cE0 : ℝ := 3*(2*(2/3)*Real.exp (Real.log 2)*geomZ (Real.log 2))

theorem cE0_nonneg : 0 ≤ cE0 := by unfold cE0; have := geomZ_nonneg (Real.log 2); positivity

theorem diagE0_end (n : ℕ) (i j : Fin (n+1)) :
    |Matrix.diagonal (endPotential0 n M) i j| ≤ cE0*efm sE n i j := by
  by_cases h : i=j
  · subst h
    rw [Matrix.diagonal_apply_eq,abs_of_nonneg (endPotential0_nonneg i)]
    refine (endPotential0_end i).trans ?_
    have m := efm_mono sE_le_log2 n i i
    have e : 3*(2*(2/3)*Real.exp (Real.log 2)*geomZ (Real.log 2)*
        (Real.exp (-Real.log 2*((i:ℕ)+(i:ℕ)))+Real.exp (-Real.log 2*(2*(((n+1:ℕ):ℝ)-1)-(i:ℕ)-(i:ℕ)))))=
        cE0*efm (Real.log 2) n i i := by
      unfold cE0 efm; push_cast; ring_nf
    rw [e]; exact mul_le_mul_of_nonneg_left m cE0_nonneg
  · rw [Matrix.diagonal_apply_ne _ h,abs_zero]
    exact mul_nonneg cE0_nonneg (efm_nonneg _ _ _ _)

/-- **`V_k` is end-bounded and `V_k-V^{(0)}=O_end(ε)`.** -/
theorem modeV_end_unif : ∃ Cd,0 ≤ Cd ∧ ∀ (M : ℕ) [NeZero M],∀ {ε : ℝ},ε ∈ Set.Icc (0:ℝ) 1 → ε*n3W 1 1 ≤ 1/2 →
    ∀ (n : ℕ) (k : Face M) (i j : Fin (n+1)),
      |modeV n M 1 1 ε k i j-Matrix.diagonal (endPotential0 n M) i j| ≤ ε*Cd*efm sE n i j ∧
      |modeV n M 1 1 ε k i j| ≤ (cE0+Cd)*efm sE n i j := by
  obtain ⟨C,C0,h⟩ := modeV_lip_unif one_pos zero_le_one
  refine ⟨C,C0,fun M _ {ε} he hsm n k i j => ?_⟩
  have d := h M he hsm n k i j
  rw [modeV_zero] at d
  have d' : |modeV n M 1 1 ε k i j-Matrix.diagonal (endPotential0 n M) i j| ≤ ε*C*efm sE n i j := d
  refine ⟨d',?_⟩
  have e0 := diagE0_end (M:=M) n i j
  have ef := efm_nonneg sE n i j
  have : ε*C*efm sE n i j ≤ C*efm sE n i j := by
    have := he.2; have := he.1; nlinarith [mul_nonneg C0 ef]
  calc |modeV n M 1 1 ε k i j| ≤ |modeV n M 1 1 ε k i j-Matrix.diagonal (endPotential0 n M) i j|+
        |Matrix.diagonal (endPotential0 n M) i j| := by
          have := abs_add_le (modeV n M 1 1 ε k i j-Matrix.diagonal (endPotential0 n M) i j)
            (Matrix.diagonal (endPotential0 n M) i j)
          rwa [sub_add_cancel] at this
    _ ≤ _ := by linarith

theorem modeV_end : ∃ Cd,0 ≤ Cd ∧ ∀ {ε : ℝ},ε ∈ Set.Icc (0:ℝ) 1 → ε*n3W 1 1 ≤ 1/2 →
    ∀ (n : ℕ) (k : Face M) (i j : Fin (n+1)),
      |modeV n M 1 1 ε k i j-Matrix.diagonal (endPotential0 n M) i j| ≤ ε*Cd*efm sE n i j ∧
      |modeV n M 1 1 ε k i j| ≤ (cE0+Cd)*efm sE n i j := by
  obtain ⟨c,c0,h⟩ := modeV_end_unif
  exact ⟨c,c0,h M⟩

/-- `W_θ=G_x(P)^{-1}V_k` in the mode `k`. -/
def modeW (n M : ℕ) [NeZero M] (ε : ℝ) (k : Face M) (θ : ℝ) : Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
  wMat (modeKernel M 1 1 ε k) (n+1) ε θ (modeV n M 1 1 ε k)

/-- The left share `W^L_θ`. -/
def modeWL (n M : ℕ) [NeZero M] (ε : ℝ) (k : Face M) (θ : ℝ) : Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
  splitL (sE/2) (modeW n M ε k θ)

/-- The smallness of `ε` needed for `G_x(P)^{-1}`. -/
def gSmall : ℝ := qConst (modeKernelConst 1 1) sK*geomZ (sK/8)

theorem gSmall_nonneg : 0 ≤ gSmall := by
  unfold gSmall; have := qConst_nonneg sK_pos modeKernelConst_nonneg'
  have := geomZ_nonneg (sK/8); positivity

theorem gInv_mode_fb {ε : ℝ} (he : 0 ≤ ε) (hsm : ε*n3W 1 1 ≤ 1/2) (hg : ε*gSmall ≤ 1/2) (n : ℕ) (k : Face M)
    (θ : ℝ) :
    IsUnit (1+ε • reflMat (divKernel (modeKernel M 1 1 ε k) θ) (n+1)).det ∧
      FBanded (gInv (modeKernel M 1 1 ε k) (n+1) ε θ-1) (2*(ε*gSmall)) (sK/8) ∧
      FBanded (gInv (modeKernel M 1 1 ε k) (n+1) ε θ) 2 (sK/8) := by
  have hg' : |ε| * (qConst (modeKernelConst 1 1) sK*geomZ (sK/8)) ≤ 1/2 := by
    rw [abs_of_nonneg he]; exact hg
  have := gInv_spec sK_pos modeKernelConst_nonneg' (hdecK he hsm k) (N:=n+1) hg' θ
  rw [abs_of_nonneg he] at this
  exact this

/-- The `θ`-Lipschitz banded constant of `G_x(P)^{-1}` for `ε ≤ 1`. -/
def gLip : ℝ := 2*qLipConst (modeKernelConst 1 1) sK*geomZ (sK/16)*2*geomZ (sK/32)

theorem gLip_nonneg : 0 ≤ gLip := by
  unfold gLip; have := qLipConst_nonneg sK_pos modeKernelConst_nonneg'
  have := geomZ_nonneg (sK/16); have := geomZ_nonneg (sK/32); positivity

theorem gInv_mode_lip {ε : ℝ} (he : ε ∈ Set.Icc (0:ℝ) 1) (hsm : ε*n3W 1 1 ≤ 1/2) (hg : ε*gSmall ≤ 1/2)
    (n : ℕ) (k : Face M) (θ θ' : ℝ) :
    FBanded (gInv (modeKernel M 1 1 ε k) (n+1) ε θ-gInv (modeKernel M 1 1 ε k) (n+1) ε θ')
      (gLip*|θ-θ'|) (sK/32) := by
  have hg' : |ε| * (qConst (modeKernelConst 1 1) sK*geomZ (sK/8)) ≤ 1/2 := by
    rw [abs_of_nonneg he.1]; exact hg
  have h := gInv_lip sK_pos modeKernelConst_nonneg' (hdecK he.1 hsm k) (N:=n+1) hg' θ θ'
  refine h.mono ?_ le_rfl
  rw [abs_of_nonneg he.1]
  have L0 : 0 ≤ 2*(qLipConst (modeKernelConst 1 1) sK*|θ-θ'|)*geomZ (sK/16)*2*geomZ (sK/32) := by
    have := qLipConst_nonneg sK_pos modeKernelConst_nonneg'
    have := geomZ_nonneg (sK/16); have := geomZ_nonneg (sK/32); positivity
  calc ε*(2*(qLipConst (modeKernelConst 1 1) sK*|θ-θ'|)*geomZ (sK/16)*2*geomZ (sK/32)) ≤
        1*(2*(qLipConst (modeKernelConst 1 1) sK*|θ-θ'|)*geomZ (sK/16)*2*geomZ (sK/32)) :=
          mul_le_mul_of_nonneg_right he.2 L0
    _ = _ := by unfold gLip; ring

theorem sum_sq_exp_le (n : ℕ) {t : ℝ} (ht : 0<t) :
    (∑ j : Fin (n+1),∑ k : Fin (n+1),Real.exp (-t*((((k:ℕ)+(j:ℕ) : ℕ)):ℝ))) ≤ geomZ t^2 := by
  have g := geom_fin_le ht (0 : Fin (n+1))
  have e (k : Fin (n+1)) : fd 0 k=((k:ℕ):ℝ) := by unfold fd; simp
  simp only [e] at g
  have s : (∑ j : Fin (n+1),∑ k : Fin (n+1),Real.exp (-t*((((k:ℕ)+(j:ℕ) : ℕ)):ℝ)))=
      (∑ k : Fin (n+1),Real.exp (-t*((k:ℕ):ℝ)))*(∑ j : Fin (n+1),Real.exp (-t*((j:ℕ):ℝ))) := by
    rw [sum_mul_sum,sum_comm]
    refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
    rw [← Real.exp_add]; push_cast; ring_nf
  rw [s,sq]
  exact mul_le_mul g g (sum_nonneg fun _ _ => (Real.exp_pos _).le) (geomZ_nonneg t)

/-- The end constants of `W_θ` and of its `θ`-difference. -/
def wConst (Cd : ℝ) : ℝ := 2*(cE0+Cd)*geomZ (sE/2)
def wLipConst (Cd : ℝ) : ℝ := gLip*(cE0+Cd)*geomZ (sE/2)
/-- The `O(ε)` constant of `W_0-V^{(0)}`. -/
def w0Const (Cd : ℝ) : ℝ := 2*gSmall*(cE0+Cd)*geomZ (sE/2)+Cd

/-- **Lemma st-spec, the inputs `W^L`**: in each real mode, `W_θ` is mirror
symmetric with `W=W^L+W^R`, `|W^L_θ(i,j)|≤C_w e^{-σ(i+j)}`,
`|W^L_θ-W^L_θ'|≤C_l e^{-σ(i+j)}|θ-θ'|`, `σ=a/6144`, and
`ΣW^L_0 ≥ 3/242-εC_0Z^2`. -/
theorem modeWL_spec_unif : ∃ Cd,0 ≤ Cd ∧ ∀ (M : ℕ) [NeZero M],∀ {ε : ℝ},ε ∈ Set.Icc (0:ℝ) 1 → ε*n3W 1 1 ≤ 1/2 → ε*gSmall ≤ 1/2 →
    ∀ (n : ℕ) (k : Face M),
      (∀ θ,modeWL n M ε k θ+mirrorMat (modeWL n M ε k θ)=modeW n M ε k θ) ∧
      (∀ θ i j,|modeWL n M ε k θ i j| ≤ wConst Cd*Real.exp (-(sE/2)*((((i:ℕ)+(j:ℕ) : ℕ)):ℝ))) ∧
      (∀ θ θ' i j,|modeWL n M ε k θ i j-modeWL n M ε k θ' i j| ≤
        wLipConst Cd*Real.exp (-(sE/2)*((((i:ℕ)+(j:ℕ) : ℕ)):ℝ))*|θ-θ'|) ∧
      3/242-ε*w0Const Cd*geomZ (sE/2)^2 ≤ ∑ j,∑ i,modeWL n M ε k 0 i j := by
  obtain ⟨Cd,Cd0,hV⟩ := modeV_end_unif
  refine ⟨Cd,Cd0,fun M _ {ε} he hsm hg n k => ?_⟩
  have hσ := sE_pos
  have Z0 := geomZ_nonneg (sE/2)
  have Cv0 : 0 ≤ cE0+Cd := add_nonneg cE0_nonneg Cd0
  set V := modeV n M 1 1 ε k
  have hVe (i j : Fin (n+1)) : |V i j| ≤ (cE0+Cd)*efm sE n i j := (hV M he hsm n k i j).2
  have rate8 : sE ≤ sK/8 := by have := sE_le; have := sK_pos; linarith
  -- end bound of W
  have Wend (θ : ℝ) (i j : Fin (n+1)) : |modeW n M ε k θ i j| ≤ wConst Cd*efm (sE/2) n i j := by
    obtain ⟨-,-,b⟩ := gInv_mode_fb he.1 hsm hg n k θ
    have := (b.mono le_rfl rate8).mul_end hVe hσ (by norm_num) Cv0 i j
    unfold modeW wMat; unfold wConst
    linarith
  -- Lipschitz
  have Wlip (θ θ' : ℝ) (i j : Fin (n+1)) :
      |(modeW n M ε k θ-modeW n M ε k θ') i j| ≤ wLipConst Cd*|θ-θ'| *efm (sE/2) n i j := by
    have l := gInv_mode_lip he hsm hg n k θ θ'
    have := (l.mono le_rfl sE_le).mul_end hVe hσ (by have := gLip_nonneg; positivity) Cv0 i j
    unfold modeW wMat; rw [← Matrix.sub_mul]; unfold wLipConst
    calc _ ≤ _ := this
      _ = _ := by ring
  -- mirror symmetry
  have Wmir (θ : ℝ) (i j : Fin (n+1)) : modeW n M ε k θ (Fin.rev i) (Fin.rev j)=modeW n M ε k θ i j := by
    unfold modeW wMat
    exact mul_mirror (gInv_mirror sK_pos modeKernelConst_nonneg' (hdecK he.1 hsm k) ε θ)
      (modeV_mirror he.1 hsm n k) i j
  refine ⟨fun θ => splitL_add_mirror _ (Wmir θ),fun θ i j => splitL_bound (Wend θ) i j,
    fun θ θ' i j => ?_,?_⟩
  · unfold modeWL
    rw [← Matrix.sub_apply,splitL_sub]
    have := splitL_bound (σ:=sE/2) (C:=wLipConst Cd*|θ-θ'|) (Wlip θ θ') i j
    calc _ ≤ _ := this
      _ = _ := by ring
  · -- the zeroth order
    set D := Matrix.diagonal (endPotential0 n M)
    have dW (i j : Fin (n+1)) : |modeW n M ε k 0 i j-D i j| ≤ ε*w0Const Cd*efm (sE/2) n i j := by
      obtain ⟨-,r,-⟩ := gInv_mode_fb he.1 hsm hg n k 0
      have := (r.mono le_rfl rate8).mul_end hVe hσ (by have := gSmall_nonneg; have := he.1; positivity) Cv0 i j
      have e : modeW n M ε k 0 i j-D i j=((gInv (modeKernel M 1 1 ε k) (n+1) ε 0-1)*V) i j+(V i j-D i j) := by
        unfold modeW wMat; rw [Matrix.sub_mul,Matrix.one_mul,Matrix.sub_apply]; ring
      rw [e]
      have d := (hV M he hsm n k i j).1
      have m := efm_mono (by linarith : sE/2 ≤ sE) n i j
      have ef := efm_nonneg sE n i j
      refine (abs_add_le _ _).trans ?_
      have : ε*Cd*efm sE n i j ≤ ε*Cd*efm (sE/2) n i j :=
        mul_le_mul_of_nonneg_left m (mul_nonneg he.1 Cd0)
      unfold w0Const
      nlinarith
    have split : (∑ j,∑ i,modeWL n M ε k 0 i j)=(∑ j,∑ i,splitL (sE/2) D i j)+
        ∑ j,∑ i,splitL (sE/2) (modeW n M ε k 0-D) i j := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      rw [← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      unfold modeWL splitL; simp only [Matrix.sub_apply]; ring
    have main : 3/242 ≤ ∑ j,∑ i,splitL (sE/2) D i j := by
      have d0 : (∑ j,∑ i,splitL (sE/2) D i j)=∑ i,leftWt (sE/2) n i i*endPotential0 n M i := by
        refine sum_congr rfl fun j _ => ?_
        rw [Finset.sum_eq_single j]
        · unfold splitL; simp only [D,Matrix.diagonal_apply_eq]
        · intro b _ hb; unfold splitL; simp only [D,Matrix.diagonal_apply_ne _ hb,mul_zero]
        · intro h; exact absurd (mem_univ j) h
      rw [d0]
      have nn (i : Fin (n+1)) : 0 ≤ leftWt (sE/2) n i i*endPotential0 n M i :=
        mul_nonneg (leftWt_nonneg _ _ _ _) (endPotential0_nonneg i)
      refine le_trans ?_ (single_le_sum (fun i _ => nn i) (mem_univ 0))
      have w : 1/2 ≤ leftWt (sE/2) n 0 0 := by
        unfold leftWt efm
        simp only [Fin.val_zero,Nat.cast_zero,add_zero,mul_zero,Real.exp_zero,sub_zero]
        have : Real.exp (-(sE/2)*(2*(n:ℝ))) ≤ 1 := Real.exp_le_one_iff.2 (by
          have : (0:ℝ) ≤ n := Nat.cast_nonneg _; nlinarith)
        rw [le_div_iff₀ (by positivity)]; linarith
      have f := endPotential0_first (n:=n) (M:=M)
      have : (1/2)*(3/121) ≤ leftWt (sE/2) n 0 0*endPotential0 n M 0 :=
        mul_le_mul w f (by norm_num) (leftWt_nonneg _ _ _ _)
      linarith
    have err : -(ε*w0Const Cd*geomZ (sE/2)^2) ≤ ∑ j,∑ i,splitL (sE/2) (modeW n M ε k 0-D) i j := by
      have b (i j : Fin (n+1)) := splitL_bound (σ:=sE/2) (C:=ε*w0Const Cd) (W:=modeW n M ε k 0-D)
        (fun i j => by rw [Matrix.sub_apply]; exact dW i j) i j
      have tot : |∑ j,∑ i,splitL (sE/2) (modeW n M ε k 0-D) i j| ≤
          ∑ j : Fin (n+1),∑ i : Fin (n+1),ε*w0Const Cd*Real.exp (-(sE/2)*((((i:ℕ)+(j:ℕ) : ℕ)):ℝ)) :=
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ =>
          (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => b i j))
      simp only [← mul_sum] at tot
      have W0 : 0 ≤ ε*w0Const Cd := by
        have := gSmall_nonneg; have := he.1; unfold w0Const; positivity
      have := sum_sq_exp_le n (by positivity : 0<sE/2)
      have := mul_le_mul_of_nonneg_left this W0
      have := (abs_le.1 tot).1
      linarith
    rw [split]; linarith

theorem modeWL_spec : ∃ Cd,0 ≤ Cd ∧ ∀ {ε : ℝ},ε ∈ Set.Icc (0:ℝ) 1 → ε*n3W 1 1 ≤ 1/2 → ε*gSmall ≤ 1/2 →
    ∀ (n : ℕ) (k : Face M),
      (∀ θ,modeWL n M ε k θ+mirrorMat (modeWL n M ε k θ)=modeW n M ε k θ) ∧
      (∀ θ i j,|modeWL n M ε k θ i j| ≤ wConst Cd*Real.exp (-(sE/2)*((((i:ℕ)+(j:ℕ) : ℕ)):ℝ))) ∧
      (∀ θ θ' i j,|modeWL n M ε k θ i j-modeWL n M ε k θ' i j| ≤
        wLipConst Cd*Real.exp (-(sE/2)*((((i:ℕ)+(j:ℕ) : ℕ)):ℝ))*|θ-θ'|) ∧
      3/242-ε*w0Const Cd*geomZ (sE/2)^2 ≤ ∑ j,∑ i,modeWL n M ε k 0 i j := by
  obtain ⟨c,c0,h⟩ := modeWL_spec_unif
  exact ⟨c,c0,h M⟩

end
end SlabHeat3D.Bonded
