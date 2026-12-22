import SlabHeat3D.Bonded.StSpecMode

/-! # M3, Lemma st-spec for the stiffness `H` in a real mode

Paper, Lemma st-spec: "Let `ε→0` with `Nε→∞`. The eigenvalues of `H` in
the mode can be labelled `λ_j=h(-2cosθ_j)`, `0≤j<N`, with `0<θ_j<π`,
`θ_j≍(j+1)/N`, `π-θ_j≍(N-j)/N`, `|θ_j-θ_l|≍|j-l|/N`, and the real unit
eigenvectors satisfy `|ψ_j(i)|≤C(1+min(i,n-i))d_j/√N`."

This file returns from the reduced equation `(P-x)y=-εW_θ y` of
`SpecCount`/`SpecAmp` to the exact stiffness of the slab at `ν=g=1`.
`h(x)=a_k+x+εF_k(θ)`, `θ=arccos(-x/2)` (clamped to `[-2,2]`), is
expanding: `|h(x)-h(y)|≥|x-y|/2` (the paper's `h'≥1/2`), by the
divided difference of the symbol. The `N` unit eigenvectors have the
distinct eigenvalues `h(-2cosθ_j)` and are therefore a basis
("these `N` solutions exhaust the dimension").
-/

namespace SlabHeat3D.Bonded
open Finset Real Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {M : ℕ} [NeZero M]

/-- `x` clamped to `[-2,2]`. -/
def clampP (x : ℝ) : ℝ := max (-2) (min 2 x)

theorem clampP_lip (x y : ℝ) : |clampP x-clampP y| ≤ |x-y| := by
  unfold clampP
  rw [max_comm (-2) (min 2 x),max_comm (-2) (min 2 y)]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  have := abs_min_sub_min_le_max 2 x 2 y
  simpa using this

theorem clampP_mem (x : ℝ) : -2 ≤ clampP x ∧ clampP x ≤ 2 := by
  unfold clampP; constructor
  · exact le_max_left _ _
  · exact max_le (by norm_num) (min_le_left _ _)

theorem clampP_cos (θ : ℝ) : clampP (-2*cos θ)=-2*cos θ := by
  unfold clampP
  have := neg_one_le_cos θ; have := cos_le_one θ
  rw [min_eq_right (by linarith),max_eq_right (by linarith)]

/-- The mode dispersion `h_k`. -/
def hMode (M : ℕ) [NeZero M] (ε : ℝ) (k : Face M) (x : ℝ) : ℝ :=
  modeA k+x+ε*symbolOf (modeKernel M 1 1 ε k) (arccos (-(clampP x)/2))

theorem hMode_cos (ε : ℝ) (k : Face M) {θ : ℝ} (h0 : 0 ≤ θ) (hπ : θ ≤ π) :
    hMode M ε k (-2*cos θ)=modeA k+(-2*cos θ)+ε*symbolOf (modeKernel M 1 1 ε k) θ := by
  unfold hMode; rw [clampP_cos,show -(-2*cos θ)/2=cos θ by ring,arccos_cos h0 hπ]

/-- `Σ|d_θ|`. -/
def dSum : ℝ := 2*modeKernelConst 1 1/sK*geomZ (sK/4)*geomZ (sK/4)

theorem dSum_nonneg : 0 ≤ dSum := by
  unfold dSum; have := modeKernelConst_nonneg'; have := geomZ_nonneg (sK/4); have := sK_pos; positivity

theorem symbol_abs_le {d : ℤ → ℝ} {B : ℝ} {σ : ℝ} (hσ : 0<σ) (hd : ∀ r,|d r| ≤ B*Real.exp (-σ*|(r:ℝ)|))
    (α : ℝ) : |symbolOf d α| ≤ B*geomZ σ := by
  unfold symbolOf geomZ
  rw [← tsum_mul_left]
  refine abs_tsum_le_of ((summable_exp_abs hσ).mul_left B) fun r => ?_
  rw [abs_mul]
  calc |d r| *|cos (r*α)| ≤ |d r| *1 := by gcongr; exact abs_cos_le_one _
    _ ≤ _ := by rw [mul_one]; exact hd r

/-- **`h'≥1/2`**: `h_k` is expanding. -/
theorem hMode_expand {ε : ℝ} (he : 0 ≤ ε) (hsm : ε*n3W 1 1 ≤ 1/2) (hd : ε*dSum ≤ 1/2) (k : Face M)
    (x y : ℝ) : 1/2*|x-y| ≤ |hMode M ε k x-hMode M ε k y| := by
  set c := modeKernel M 1 1 ε k
  set u := clampP x; set v := clampP y
  have mu := clampP_mem x; have mv := clampP_mem y
  set α := arccos (-u/2); set β := arccos (-v/2)
  have cα : cos α=-u/2 := cos_arccos (by linarith) (by linarith)
  have cβ : cos β=-v/2 := cos_arccos (by linarith) (by linarith)
  have sd := symbol_divKernel sK_pos modeKernelConst_nonneg' (hdecK he hsm k) β α
  rw [cα,cβ] at sd
  have sb : |symbolOf (divKernel c β) α| ≤ dSum := by
    have := symbol_abs_le (by have := sK_pos; positivity : 0<sK/4)
      (divKernel_abs sK_pos modeKernelConst_nonneg' (hdecK he hsm k) β) α
    unfold dSum; linarith
  have F : |symbolOf c α-symbolOf c β| ≤ |x-y| *dSum := by
    rw [← sd,show -2*(-u/2-(-v/2))=u-v by ring,abs_mul]
    exact mul_le_mul (clampP_lip x y) sb (abs_nonneg _) (abs_nonneg _)
  have e : hMode M ε k x-hMode M ε k y=(x-y)+ε*(symbolOf c α-symbolOf c β) := by
    unfold hMode; ring
  rw [e]
  have t := abs_sub_abs_le_abs_sub (x-y) (-(ε*(symbolOf c α-symbolOf c β)))
  rw [sub_neg_eq_add,abs_neg,abs_mul,abs_of_nonneg he] at t
  have : ε*|symbolOf c α-symbolOf c β| ≤ 1/2*|x-y| := by
    calc ε*|symbolOf c α-symbolOf c β| ≤ ε*(|x-y| *dSum) := mul_le_mul_of_nonneg_left F he
      _ = (ε*dSum)*|x-y| := by ring
      _ ≤ 1/2*|x-y| := mul_le_mul_of_nonneg_right hd (abs_nonneg _)
  linarith

/-- The bound of the column symbol. -/
def fSum : ℝ := modeKernelConst 1 1*geomZ sK

theorem hMode_range {ε : ℝ} (he : 0 ≤ ε) (hsm : ε*n3W 1 1 ≤ 1/2) (hf : ε*fSum ≤ 1/2) (k : Face M) (θ : ℝ) :
    1/2 ≤ modeA k+(-2*cos θ)+ε*symbolOf (modeKernel M 1 1 ε k) θ ∧
      modeA k+(-2*cos θ)+ε*symbolOf (modeKernel M 1 1 ε k) θ ≤ 14 := by
  have r := modeA_range k
  have s := symbol_abs_le sK_pos (hdecK he hsm k) θ
  have hb : |ε*symbolOf (modeKernel M 1 1 ε k) θ| ≤ 1/2 := by
    rw [abs_mul,abs_of_nonneg he]
    calc ε*|symbolOf (modeKernel M 1 1 ε k) θ| ≤ ε*fSum := mul_le_mul_of_nonneg_left (by unfold fSum; exact s) he
      _ ≤ 1/2 := hf
  have := neg_one_le_cos θ; have := cos_le_one θ
  constructor <;> linarith [(abs_le.1 hb).1,(abs_le.1 hb).2]

/-! ### Monotonicity of the constants of `SpecCount`/`SpecAmp` in `L` -/

theorem endLip_le {s C ε : ℝ} (hC : 0 ≤ C) (he : |ε| ≤ 1) : endLip s C ε ≤ endLip s C 1 := by
  unfold endLip
  have := lipConst_nonneg (s:=s) hC; have := rowConst_nonneg (s:=s) hC
  rw [abs_one]; gcongr

theorem endLip_nonneg {s C ε : ℝ} (hC : 0 ≤ C) : 0 ≤ endLip s C ε := by
  unfold endLip
  have := lipConst_nonneg (s:=s) hC; have := rowConst_nonneg (s:=s) hC; positivity

theorem theta1_pos' {c0 L : ℝ} (hc0 : 0<c0) (hL : 0 ≤ L) : 0<theta1 c0 L := by
  unfold theta1; exact lt_min (by positivity) (by positivity)

theorem theta1_anti {c0 L L' : ℝ} (hc0 : 0<c0) (hL : 0 ≤ L) (h : L ≤ L') : theta1 c0 L' ≤ theta1 c0 L := by
  unfold theta1
  exact min_le_min le_rfl (div_le_div_of_nonneg_left hc0.le (by positivity) (by linarith))

theorem phaseM_mono {c0 B L L' : ℝ} (hB : 0 ≤ B) (hc0 : 0<c0) (hL : 0 ≤ L) (h : L ≤ L') :
    phaseM c0 B L ≤ phaseM c0 B L' := by
  unfold phaseM phaseQ
  have t := theta1_anti hc0 hL h; have t0 := theta1_pos' hc0 (hL.trans h)
  have Q : 2*B+(2+B)*L ≤ 2*B+(2+B)*L' := by nlinarith
  have Q0 : 0 ≤ 2*B+(2+B)*L := by positivity
  have Q1 : 0 ≤ 2*B+(2+B)*L' := by linarith
  gcongr

theorem sinConst_mono {c0 L L' : ℝ} (hc0 : 0<c0) (hL : 0 ≤ L) (h : L ≤ L') : sinConst c0 L ≤ sinConst c0 L' := by
  unfold sinConst
  have t := theta1_anti hc0 hL h; have t0 := theta1_pos' hc0 (hL.trans h)
  have := pi_pos
  gcongr

theorem ampConst_mono {c0 L L' : ℝ} (hc0 : 0<c0) (hL : 0 ≤ L) (h : L ≤ L') : ampConst c0 L ≤ ampConst c0 L' := by
  unfold ampConst
  have t := theta1_anti hc0 hL h; have t0 := theta1_pos' hc0 (hL.trans h)
  gcongr

theorem dWeight_nonneg {ε θ : ℝ} (hε : 0<ε) (hθ : θ ∈ Set.Ioo 0 π) : 0 ≤ dWeight ε θ := by
  unfold dWeight
  exact le_min zero_le_one (le_min (div_nonneg hθ.1.le hε.le) (by linarith [hθ.2]))


theorem freq_inj {N : ℕ} {a : ℝ} (ha : 0<a) (θ : ℕ → ℝ) (hθ : ∀ j<N,θ j ∈ Set.Ioo 0 π)
    (sp : ∀ j<N,∀ l<N,a*|(j:ℝ)-l|/(N:ℝ) ≤ |θ j-θ l|) (h : ℝ → ℝ)
    (hexp : ∀ x y,1/2*|x-y| ≤ |h x-h y|) {j l : ℕ} (hj : j<N) (hl : l<N)
    (e : h (-2*cos (θ j))=h (-2*cos (θ l))) : j=l := by
  have E := hexp (-2*cos (θ j)) (-2*cos (θ l))
  rw [e,sub_self,abs_zero] at E
  have c : cos (θ j)=cos (θ l) := by
    have := abs_nonneg ((-2*cos (θ j))-(-2*cos (θ l)))
    have : |(-2*cos (θ j))-(-2*cos (θ l))|=0 := by linarith
    have := abs_eq_zero.1 this; linarith
  have tj := hθ j hj; have tl := hθ l hl
  have eq := Real.injOn_cos ⟨tj.1.le,tj.2.le⟩ ⟨tl.1.le,tl.2.le⟩ c
  have s := sp j hj l hl
  have Np : (0:ℝ)<N := by have : 0<N := by omega
                          exact_mod_cast this
  rw [eq,sub_self,abs_zero,div_le_iff₀ Np,zero_mul] at s
  have z : |(j:ℝ)-l|=0 := le_antisymm (by nlinarith [abs_nonneg ((j:ℝ)-l)]) (abs_nonneg _)
  have : (j:ℝ)=l := by linarith [abs_eq_zero.1 z]
  exact_mod_cast this

theorem eig_linInd {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (ψ : ℕ → Fin N → ℝ) (μ : ℕ → ℝ)
    (hμ : ∀ j l,j<N → l<N → μ j=μ l → j=l) (heig : ∀ j<N,H *ᵥ ψ j=μ j • ψ j)
    (hn : ∀ j<N,(∑ i,ψ j i^2)=1) : LinearIndependent ℝ (fun j : Fin N => ψ j) := by
  refine Module.End.eigenvectors_linearIndependent' (toLin' H) (fun j : Fin N => μ j) ?_ (fun j => ψ j)
    fun j => ⟨?_,?_⟩
  · intro j l hjl
    exact Fin.ext (hμ j l j.isLt l.isLt hjl)
  · rw [Module.End.mem_eigenspace_iff,toLin'_apply]; exact heig j j.isLt
  · intro h0
    have := hn j j.isLt
    simp only at h0
    rw [h0] at this; simp at this

set_option maxHeartbeats 1000000 in
/-- **Lemma st-spec for `H` in a real mode.** Let `ε→0` with `Nε→∞`,
`N=n+1`. There are frequencies `0<θ_j<π`, `θ_j≍(j+1)/N`,
`π-θ_j≍(N-j)/N`, `|θ_j-θ_l|≥a|j-l|/N`, and real unit eigenvectors `ψ_j`
of `H_k` with eigenvalue `h_k(-2cosθ_j)` and
`|ψ_j(i)|≤C(1+min(i,n-i))d_j/√N`; `h_k` is expanding with
`|h(x)-h(y)|≥|x-y|/2`, the eigenvalues lie in `[1/2,14]`, and the `N`
eigenvectors are linearly independent, hence exhaust the dimension. -/
theorem st_spec_mode_unif : ∃ ε0,0<ε0 ∧ ∃ A a Camp : ℝ,0<a ∧ ∀ (M : ℕ) [NeZero M],∀ {ε : ℝ},0<ε → ε ≤ ε0 → ∀ (n : ℕ) (k : Face M),
    A ≤ ε*((n+1:ℕ):ℝ) →
    ∃ θ : ℕ → ℝ,∃ ψ : ℕ → Fin (n+1) → ℝ,
      (∀ j<n+1,θ j ∈ Set.Ioo 0 π ∧ a*((j:ℝ)+1)/((n+1:ℕ):ℝ) ≤ θ j ∧
        a*(((n+1:ℕ):ℝ)-j)/((n+1:ℕ):ℝ) ≤ π-θ j ∧
        θ j ≤ ((j:ℝ)+1)*π/((n+1:ℕ):ℝ) ∧ π-θ j ≤ 2*(((n+1:ℕ):ℝ)-j)*π/((n+1:ℕ):ℝ)) ∧
      (∀ j<n+1,∀ l<n+1,a*|(j:ℝ)-l|/((n+1:ℕ):ℝ) ≤ |θ j-θ l|) ∧
      (∀ j<n+1,(∑ i,ψ j i^2)=1 ∧
        realBlock (exactStiffness n M 1 1 ε) k *ᵥ ψ j=hMode M ε k (-2*cos (θ j)) • ψ j ∧
        ∀ i : Fin (n+1),|ψ j i| ≤ Camp*(1+(min (i:ℕ) (n+1-1-(i:ℕ)) : ℕ))*dWeight ε (θ j)/√((n+1:ℕ):ℝ)) ∧
      (∀ x y,1/2*|x-y| ≤ |hMode M ε k x-hMode M ε k y|) ∧
      (∀ j<n+1,1/2 ≤ hMode M ε k (-2*cos (θ j)) ∧ hMode M ε k (-2*cos (θ j)) ≤ 14) ∧
      LinearIndependent ℝ (fun j : Fin (n+1) => ψ j) := by
  obtain ⟨Cd,Cd0,hW⟩ := modeWL_spec_unif
  have hs : 0<sE/2 := by have := sE_pos; positivity
  have Z0 := geomZ_nonneg (sE/2)
  have Cv0 : 0 ≤ cE0+Cd := add_nonneg cE0_nonneg Cd0
  have wC0 : 0 ≤ wConst Cd := by unfold wConst; positivity
  have wL0 : 0 ≤ wLipConst Cd := by unfold wLipConst; have := gLip_nonneg; positivity
  set C := wConst Cd+wLipConst Cd with hCdef
  have hC : 0 ≤ C := add_nonneg wC0 wL0
  set c0 : ℝ := 3/968 with hc0def
  have hc0 : 0<c0 := by norm_num [hc0def]
  set L1 := endLip (sE/2) C 1
  have L10 : 0 ≤ L1 := endLip_nonneg hC
  set B := 4*rowConst (sE/2) C
  have B0 : 0 ≤ B := by have := rowConst_nonneg (s:=sE/2) hC; positivity
  set T := 1+|n3W 1 1|+|gSmall|+|w0Const Cd*geomZ (sE/2)^2|+|rowConst (sE/2) C|+|L1|+
    |rowConst (sE/2) C^2|+|duhamelConst (sE/2) C|+|dSum|+|fSum| with hT
  have A1 := abs_nonneg (n3W 1 1); have A2 := abs_nonneg gSmall
  have A3 := abs_nonneg (w0Const Cd*geomZ (sE/2)^2); have A4 := abs_nonneg (rowConst (sE/2) C)
  have A5 := abs_nonneg L1; have A6 := abs_nonneg (rowConst (sE/2) C^2)
  have A7 := abs_nonneg (duhamelConst (sE/2) C); have A8 := abs_nonneg dSum; have A9 := abs_nonneg fSum
  have T1 : 1 ≤ T := by rw [hT]; linarith
  have th0 := theta1_pos' hc0 L10
  refine ⟨1/(4000*T),by positivity,4*phaseM c0 B L1+8/c0+4*sinConst c0 L1,theta1 c0 L1,4*ampConst c0 L1,
    th0,fun M _ {ε} hε hε0 n k hA => ?_⟩
  have εT : ε*T ≤ 1/4000 := by
    calc ε*T ≤ 1/(4000*T)*T := mul_le_mul_of_nonneg_right hε0 (by linarith)
      _ = 1/4000 := by field_simp
  have small (X : ℝ) (hX : |X| ≤ T) : ε*X ≤ 1/4000 :=
    le_trans (mul_le_mul_of_nonneg_left ((le_abs_self X).trans hX) hε.le) εT
  have he1 : ε ≤ 1 := by nlinarith
  have hsm : ε*n3W 1 1 ≤ 1/2 := by have := small (n3W 1 1) (by rw [hT]; linarith); linarith
  have hg : ε*gSmall ≤ 1/2 := by have := small gSmall (by rw [hT]; linarith); linarith
  have hw0 : ε*(w0Const Cd*geomZ (sE/2)^2) ≤ 1/4000 := small _ (by rw [hT]; linarith)
  have hq : ε*rowConst (sE/2) C ≤ 1/2 := by have := small (rowConst (sE/2) C) (by rw [hT]; linarith); linarith
  set L := endLip (sE/2) C ε
  have L0 : 0 ≤ L := endLip_nonneg hC
  have hLL : L ≤ L1 := endLip_le hC (by rw [abs_of_pos hε]; exact he1)
  have hsmL : ε*L ≤ 1/8 := by
    have := small L1 (by rw [hT]; linarith)
    have := mul_le_mul_of_nonneg_left hLL hε.le; linarith
  have hc : 4*ε*rowConst (sE/2) C^2 ≤ c0 := by
    have := small (rowConst (sE/2) C^2) (by rw [hT]; linarith); rw [hc0def]; linarith
  have hD : ε*duhamelConst (sE/2) C ≤ 1/32 := by have := small (duhamelConst (sE/2) C) (by rw [hT]; linarith); linarith
  have hd : ε*dSum ≤ 1/2 := by have := small dSum (by rw [hT]; linarith); linarith
  have hf : ε*fSum ≤ 1/2 := by have := small fSum (by rw [hT]; linarith); linarith
  obtain ⟨hsplit,hbound,hlip,hpos0⟩ := hW M ⟨hε.le,he1⟩ hsm hg n k
  set WL := modeWL n M ε k
  have hL' : ∀ θ (i j : Fin (n+1)),|WL θ i j| ≤ C*Real.exp (-(sE/2)*((((i:ℕ)+(j:ℕ) : ℕ)):ℝ)) := fun θ i j =>
    (hbound θ i j).trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)
  have hLip' : ∀ θ θ' (i j : Fin (n+1)),|WL θ i j-WL θ' i j| ≤
      C*Real.exp (-(sE/2)*((((i:ℕ)+(j:ℕ) : ℕ)):ℝ))*|θ-θ'| := fun θ θ' i j =>
    (hlip θ θ' i j).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le) (abs_nonneg _))
  have hpos : 2*c0 ≤ ∑ j,∑ i,WL 0 i j := by rw [hc0def]; linarith
  have Npos : (0:ℝ)<((n+1:ℕ):ℝ) := by positivity
  have hAN : (4*phaseM c0 B L1+8/c0+4*sinConst c0 L1)/ε ≤ ((n+1:ℕ):ℝ) := by
    rw [div_le_iff₀ hε]; linarith
  have pM := phaseM_mono B0 hc0 L0 hLL
  have sC := sinConst_mono hc0 L0 hLL
  have pM0 : 0 ≤ phaseM c0 B L := by
    unfold phaseM phaseQ; have := theta1_pos' hc0 L0; positivity
  have sC0 : 0 ≤ sinConst c0 L := by unfold sinConst; have := theta1_pos' hc0 L0; have := pi_pos; positivity
  have hN : PhaseSize (n+1) ε c0 B L := by
    refine ⟨by omega,?_,?_⟩
    · refine le_trans ?_ hAN
      gcongr
      have : 0 ≤ 8/c0 := by positivity
      linarith
    · refine le_trans ?_ hAN
      rw [show 8/(ε*c0)=(8/c0)/ε by field_simp]
      gcongr
      linarith
  have hNs : 4*sinConst c0 L/ε ≤ ((n+1:ℕ):ℝ) := by
    refine le_trans ?_ hAN
    gcongr
    have : 0 ≤ 8/c0 := by positivity
    linarith
  have hD' : ε*duhamelConst (sE/2) C<1 := by linarith
  -- the frequencies
  have F := fun j (hj : j<n+1) => st_spec_frequencies hs hC WL hL' hLip' hpos hc0 hε he1 hq hsmL hc hD' hN j hj
  choose! θ hθ using F
  have V := fun j (hj : j<n+1) => st_spec_vector hs hC WL hL' hLip' hpos hc0 hε he1 hq hsmL hc hD hNs
    (hθ j hj).1 (hθ j hj).2.1
  choose! ψ hψ using V
  have hPH := endB_phaseHyp hs hC WL hL' hLip' hpos hc0 hε he1 hq hsmL hc
  have th := theta1_anti hc0 L0 hLL
  have a2 : theta1 c0 L1 ≤ π/2 := theta1_le c0 L1
  have hp := pi_pos
  -- the spacing
  have spacing : ∀ j<n+1,∀ l<n+1,theta1 c0 L1*|(j:ℝ)-l|/((n+1:ℕ):ℝ) ≤ |θ j-θ l| := by
    have one (j l : ℕ) (hj : j<n+1) (hl : l<n+1) (hjl : θ j ≤ θ l) :
        theta1 c0 L1*|(j:ℝ)-l|/((n+1:ℕ):ℝ) ≤ |θ j-θ l| := by
      have r := hPH.root_spacing hN (hθ j hj).1 (hθ l hl).1 hjl (hθ j hj).2.1 (hθ l hl).2.1
      have lj : (j:ℝ) ≤ l := by
        have : 0 ≤ ((n+1:ℕ):ℝ)/2*(θ l-θ j) := by apply mul_nonneg (by positivity); linarith
        nlinarith [r.1]
      rw [abs_of_nonpos (by linarith : (j:ℝ)-l ≤ 0),abs_of_nonpos (by linarith : θ j-θ l ≤ 0),
        div_le_iff₀ Npos]
      nlinarith [r.2]
    intro j hj l hl
    rcases le_total (θ j) (θ l) with h|h
    · exact one j l hj hl h
    · rw [abs_sub_comm (j:ℝ),abs_sub_comm (θ j)]; exact one l j hl hj h
  -- the eigenvectors of H
  have eig : ∀ j<n+1,realBlock (exactStiffness n M 1 1 ε) k *ᵥ ψ j=hMode M ε k (-2*cos (θ j)) • ψ j := by
    intro j hj
    have hv := (hψ j hj).2.1
    have tj := (hθ j hj).1
    rw [hsplit] at hv
    obtain ⟨hu,-,-⟩ := gInv_mode_fb hε.le hsm hg n k (θ j)
    have := (eigen_iff (a:=modeA k) sK_pos modeKernelConst_nonneg' (hdecK hε.le hsm k)
      (modeKernel_even one_pos zero_le_one hε.le hsm k) (θ j) hu (modeV n M 1 1 ε k) (ψ j)).2 hv
    rw [stiffness_mode_H hε.le hsm n k,hMode_cos ε k tj.1.le tj.2.le]
    exact this
  have hexp := hMode_expand hε.le hsm hd k
  refine ⟨θ,ψ,fun j hj => ?_,spacing,fun j hj => ⟨(hψ j hj).1,eig j hj,fun i => ?_⟩,hexp,fun j hj => ?_,?_⟩
  · obtain ⟨t,-,-,-,b1,b2,b3,b4⟩ := hθ j hj
    refine ⟨t,?_,?_,b2,b4⟩
    · refine le_trans ?_ b1
      gcongr
    · refine le_trans ?_ b3
      have : (0:ℝ) ≤ ((n+1:ℕ):ℝ)-j := by
        have : (j:ℝ)+1 ≤ ((n+1:ℕ):ℝ) := by exact_mod_cast hj
        linarith
      calc _ ≤ π/2*(((n+1:ℕ):ℝ)-j)/((n+1:ℕ):ℝ) := by gcongr
        _ = _ := by field_simp
  · have b := (hψ j hj).2.2 i
    refine b.trans ?_
    have dw := dWeight_nonneg hε (hθ j hj).1
    have am := ampConst_mono hc0 L0 hLL
    gcongr
  · have tj := (hθ j hj).1
    rw [hMode_cos ε k tj.1.le tj.2.le]
    exact hMode_range hε.le hsm hf k (θ j)
  · exact eig_linInd _ ψ (fun j => hMode M ε k (-2*cos (θ j)))
      (fun j l hj hl e => freq_inj th0 θ (fun j hj => (hθ j hj).1) spacing _ hexp hj hl e) eig
      (fun j hj => (hψ j hj).1)

theorem st_spec_mode : ∃ ε0,0<ε0 ∧ ∃ A a Camp : ℝ,0<a ∧ ∀ {ε : ℝ},0<ε → ε ≤ ε0 → ∀ (n : ℕ) (k : Face M),
    A ≤ ε*((n+1:ℕ):ℝ) →
    ∃ θ : ℕ → ℝ,∃ ψ : ℕ → Fin (n+1) → ℝ,
      (∀ j<n+1,θ j ∈ Set.Ioo 0 π ∧ a*((j:ℝ)+1)/((n+1:ℕ):ℝ) ≤ θ j ∧
        a*(((n+1:ℕ):ℝ)-j)/((n+1:ℕ):ℝ) ≤ π-θ j ∧
        θ j ≤ ((j:ℝ)+1)*π/((n+1:ℕ):ℝ) ∧ π-θ j ≤ 2*(((n+1:ℕ):ℝ)-j)*π/((n+1:ℕ):ℝ)) ∧
      (∀ j<n+1,∀ l<n+1,a*|(j:ℝ)-l|/((n+1:ℕ):ℝ) ≤ |θ j-θ l|) ∧
      (∀ j<n+1,(∑ i,ψ j i^2)=1 ∧
        realBlock (exactStiffness n M 1 1 ε) k *ᵥ ψ j=hMode M ε k (-2*cos (θ j)) • ψ j ∧
        ∀ i : Fin (n+1),|ψ j i| ≤ Camp*(1+(min (i:ℕ) (n+1-1-(i:ℕ)) : ℕ))*dWeight ε (θ j)/√((n+1:ℕ):ℝ)) ∧
      (∀ x y,1/2*|x-y| ≤ |hMode M ε k x-hMode M ε k y|) ∧
      (∀ j<n+1,1/2 ≤ hMode M ε k (-2*cos (θ j)) ∧ hMode M ε k (-2*cos (θ j)) ≤ 14) ∧
      LinearIndependent ℝ (fun j : Fin (n+1) => ψ j) := by
  obtain ⟨e0,e00,A,a,Camp,a0,h⟩ := st_spec_mode_unif
  exact ⟨e0,e00,A,a,Camp,a0,h M⟩

end
end SlabHeat3D.Bonded
