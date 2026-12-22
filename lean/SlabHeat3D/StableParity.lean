import SlabHeat3D.StableEqual
import SlabHeat3D.InnerBandE

/-! # M3, the proof of (stable): mirror parity and the window norm

Paper (technical.tex): "restrict the two normal angles in the exact
stiffness basis to `[θ_*,π-θ_*]` for fixed small `θ_*>0`. Denote this
restriction on opposite polarizations by `E`. Mirror oddness forces the two
normal indices to have opposite parity."

The layer block of the exact stiffness commutes with the normal reversal and
has simple spectrum (Lemma gap-face), so each layer eigenvector is even or
odd (`eig_parity`). A mirror-odd site matrix then has no diagonal mode
coefficient (`modeCoef_mirror`). On the sector, `E` (which keeps the pairs
with equal transverse modes and distinct normal indices) therefore misses no
window coefficient: the window norm `eNormSq` read by Lemma le:inner-band is
at most `‖EY‖²` (`eNorm_sector`). The chart `diag(A,1)` changes it by
`O(‖A-1‖)` (`eNorm_chart`).
-/

namespace SlabHeat3D.EulerSum
open Filter Topology Matrix Finset Real
open scoped InnerProductSpace Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-! ### Parity of the layer eigenvectors -/

/-- **Parity in a simple spectrum.** The eigenvectors of a symmetric matrix
commuting with the reversal, with distinct eigenvalues, are even or odd. -/
theorem eig_parity {n : ℕ} {B : Matrix (Fin (n+1)) (Fin (n+1)) ℝ} (hB : Bᵀ=B)
    (hm : ∀ l j,B (Fin.rev l) (Fin.rev j)=B l j) {φ : Fin (n+1) → Fin (n+1) → ℝ} {lam : Fin (n+1) → ℝ}
    (orth : ∀ j l,∑ i,φ j i*φ l i=if j=l then 1 else 0) (eig : ∀ j,B *ᵥ φ j=lam j • φ j)
    (simple : ∀ j l,j ≠ l → lam j ≠ lam l) (j : Fin (n+1)) :
    ∃ σ : ℝ,σ^2=1 ∧ ∀ i,φ j (Fin.rev i)=σ*φ j i := by
  set ψ : Fin (n+1) → ℝ := fun i => φ j (Fin.rev i)
  have hψ : B *ᵥ ψ=lam j • ψ := by
    funext i
    have e := congrFun (eig j) (Fin.rev i)
    simp only [mulVec,dotProduct,Pi.smul_apply,smul_eq_mul] at e ⊢
    rw [← e]
    exact Fintype.sum_equiv Fin.revPerm _ _ fun m => by
      simp only [ψ,Fin.revPerm_apply]; rw [hm i m]
  have o (l : Fin (n+1)) (hl : l ≠ j) : ∑ i,ψ i*φ l i=0 :=
    eig_orth hB hψ (eig l) (simple j l (Ne.symm hl))
  set σ := ∑ i,ψ i*φ j i
  have c (i : Fin (n+1)) : ψ i=σ*φ j i := by
    calc ψ i=∑ i',ψ i'*(if i'=i then 1 else 0) := by simp
      _ = ∑ i',ψ i'*∑ l,φ l i'*φ l i := by simp only [layer_complete orth]
      _ = ∑ i',∑ l,ψ i'*(φ l i'*φ l i) := by simp only [Finset.mul_sum]
      _ = ∑ l,∑ i',ψ i'*(φ l i'*φ l i) := Finset.sum_comm
      _ = ∑ l,(∑ i',ψ i'*φ l i')*φ l i := by simp only [Finset.sum_mul,mul_assoc]
      _ = σ*φ j i := by
        rw [Finset.sum_eq_single j (fun l _ hl => by rw [o l hl,zero_mul]) (by simp)]
  refine ⟨σ,?_,c⟩
  have n1 : ∑ i,ψ i^2=1 := by
    have := orth j j
    rw [if_pos rfl] at this
    rw [← this]
    exact Fintype.sum_equiv Fin.revPerm _ _ fun i => by simp only [ψ,Fin.revPerm_apply,sq]
  have n2 : ∑ i,ψ i^2=σ^2 := by
    have := orth j j
    rw [if_pos rfl] at this
    simp only [c,mul_pow]
    rw [← Finset.mul_sum]
    simp only [sq] at this ⊢
    rw [this,mul_one]
  linarith

/-- **`S=K_0^{-1}E` for the exact stiffness, with the transposition and
the parity**: the data of `stable_window_exact`, the symmetries
`φ(-k)=φ k`, `θ(-k)=θ k`, `T S=S T` for the transposition `T`
(`commute_of_inverse`), and the mirror parity of the layer eigenvectors
(the spacing of Lemma gap-face makes each layer spectrum simple). -/
theorem stable_window_par : ∃ ε0,0<ε0 ∧ ∃ A0 c A : ℝ,0<c ∧ ∀ (M : ℕ) [NeZero M] {ε : ℝ},0<ε → ε ≤ ε0 →
    ∀ n : ℕ,A0 ≤ ε*((n+1:ℕ):ℝ) →
    ∃ φ : Face M → Fin (n+1) → Fin (n+1) → ℝ,∃ θ : Face M → Fin (n+1) → ℝ,
      (∀ k j l,∑ i,φ k j i*φ k l i=if j=l then 1 else 0) ∧ (∀ k j,θ k j ∈ Set.Icc 0 π) ∧
      (∀ k j,Bonded.realBlock (exactStiffness n M 1 1 ε) k *ᵥ φ k j=
        Bonded.hMode M ε k (-2*Real.cos (θ k j)) • φ k j) ∧
      (∀ k,φ (-k)=φ k) ∧ (∀ k,θ (-k)=θ k) ∧
      (∀ k j,∃ σ : ℝ,σ^2=1 ∧ ∀ i,φ k j (Fin.rev i)=σ*φ k j i) ∧
      ∀ θs,0<θs → ∃ S : QSpace n M →L[ℝ] QSpace n M,
        S.comp (kMap (energyRoot n M ε))=eMap φ θ θs ∧ S.comp (eMap φ θ θs)=S ∧
        ContinuousLinearMap.adjoint S=-S ∧ ‖S‖ ≤ π*((n+1:ℕ):ℝ)/(c*θs) ∧
        ‖bMap.comp S‖ ≤ 2*abs A*π*Real.sqrt ((n+1:ℕ):ℝ)/(c*θs) ∧ tMap.comp S=S.comp tMap := by
  obtain ⟨ε0,ε00,A0,c,A,c0,hd⟩ := gap_face_data
  refine ⟨ε0,ε00,A0,c,A,c0,fun M _ ε hε hε0 n hA => ?_⟩
  obtain ⟨φ,θ,h,hθ,eigH,eig,gapc,up,upπ,amp,hφ,hθn⟩ := hd M hε hε0 n hA
  have simple (k : Face M) (j l : Fin (n+1)) (hjl : j ≠ l) :
      Bonded.hMode M ε k (-2*Real.cos (θ k j)) ≠ Bonded.hMode M ε k (-2*Real.cos (θ k l)) := by
    intro e
    have g := gapc k j l
    rw [e,sub_self,abs_zero] at g
    have d0 : 0 < |((j:ℕ):ℝ)-(l:ℕ)| :=
      abs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast fun q : (j:ℕ)=l => hjl (Fin.ext q)))
    have hj : ((j:ℕ):ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.mp j.2
    have hl : ((l:ℕ):ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.mp l.2
    have m0 : 0<min (((j:ℕ):ℝ)+(l:ℕ)+2) (2*((n+1:ℕ):ℝ)-(j:ℕ)-(l:ℕ)) := by
      refine lt_min (by positivity) ?_
      push_cast; linarith
    have : 0<c*(|((j:ℕ):ℝ)-(l:ℕ)| * min (((j:ℕ):ℝ)+(l:ℕ)+2) (2*((n+1:ℕ):ℝ)-(j:ℕ)-(l:ℕ)))/((n+1:ℕ):ℝ)^2 := by
      positivity
    linarith
  have par (k : Face M) (j : Fin (n+1)) : ∃ σ : ℝ,σ^2=1 ∧ ∀ i,φ k j (Fin.rev i)=σ*φ k j i :=
    eig_parity (realBlock_symm (exactStiffness_translInv (n:=n) (M:=M) (ε:=ε) one_pos zero_le_one hε.le)
        (exact_symm 1 1 ε) k)
      (Bonded.realBlock_mirror (fun i i' => exactStiffness_site_perm (n:=n) (M:=M) mirrorSite
        (gibbs_mirror_perm one_pos zero_le_one hε.le) i i') k) (h k) (eigH k) (simple k) j
  refine ⟨φ,θ,h,hθ,eigH,hφ,hθn,par,fun θs hθs => ?_⟩
  obtain ⟨S,hSK,hSE,hS,hn,hb⟩ := stable_window h hφ (energyRoot_symm ε) eig hθn c0 hθs
    (fun α => Real.sqrt_nonneg _) gapc up upπ amp
  refine ⟨S,hSK,hSE,hS,hn,hb,commute_of_inverse hSK hSE ?_ ?_ (kMap_transpose _) (eMap_transpose hφ hθn θs)
    tMap_tMap⟩
  · ext1 v; refine toMat_inj ?_
    show winE φ θ θs (winE φ θ θs (toMat v))=winE φ θ θs (toMat v)
    exact winE_idem h hφ hθn θs _
  · ext1 v; refine toMat_inj ?_
    show liouv (energyRoot n M ε) (winE φ θ θs (toMat v))=winE φ θ θs (liouv (energyRoot n M ε) (toMat v))
    exact liouv_winE h hφ (energyRoot_symm ε) eig hθn θs _

variable {n M : ℕ} [NeZero M]

/-- **A mirror-odd matrix has no diagonal mode coefficient.** -/
theorem modeCoef_mirror {φ : Face M → Fin (n+1) → Fin (n+1) → ℝ} {Z : Matrix (Site n M) (Site n M) ℝ}
    (hZ : ∀ s t,Z (mirrorSite s) (mirrorSite t)=-Z s t) {α : Face M × Fin (n+1)} {σ : ℝ} (hσ : σ^2=1)
    (hp : ∀ i,φ α.1 α.2 (Fin.rev i)=σ*φ α.1 α.2 i) : modeCoef φ Z α α=0 := by
  have hU (s : Site n M) : modeU φ (mirrorSite s) α=(σ:ℂ)*modeU φ s α := by
    simp only [modeU,modeVec]
    have e : mirrorSite s=(Fin.rev s.1,s.2) := rfl
    rw [e,hp]; push_cast; ring
  have hσc : (σ:ℂ)^2=1 := by exact_mod_cast hσ
  have key : ∑ s,∑ t,star (modeU φ s α)*(Z s t:ℂ)*modeU φ t α=
      ∑ s,∑ t,-(star (modeU φ s α)*(Z s t:ℂ)*modeU φ t α) := by
    refine Fintype.sum_equiv mirrorSite _ _ fun s => ?_
    refine Fintype.sum_equiv mirrorSite _ _ fun t => ?_
    have sσ : star (σ:ℂ)=σ := Complex.conj_ofReal σ
    rw [hU s,hU t,hZ s t,star_mul',sσ]
    push_cast
    linear_combination (-(star (modeU φ s α)*(Z s t:ℂ)*modeU φ t α))*hσc
  rw [modeCoef_sum]
  simp only [Finset.sum_neg_distrib] at key
  linear_combination (1/2:ℂ)*key

/-! ### The window norm on the sector -/

omit [NeZero M] in
theorem sector_pick_transl {Y : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ} (hY : SectorSym Y)
    (a b : Fin 2) : TranslInv (pickBlock Y a b) := by
  intro c s t
  have e := congrFun (congrFun (hY.2.1 c) (leg a (translSite c s))) (leg b (translSite c t))
  fin_cases a <;> fin_cases b <;> simpa [pickBlock,leg,coordPerm] using e.symm

omit [NeZero M] in
theorem sector_pick_mirror {Y : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ} (hY : SectorSym Y)
    (a b : Fin 2) (s t : Site n M) : pickBlock Y a b (mirrorSite s) (mirrorSite t)=-pickBlock Y a b s t := by
  have e := congrFun (congrFun hY.2.2.2 (leg a (mirrorSite s))) (leg b (mirrorSite t))
  have r : -pickBlock Y a b s t=-(-pickBlock Y a b (mirrorSite s) (mirrorSite t)) := by
    fin_cases a <;> fin_cases b <;> simp [pickBlock,leg,coordPerm] at e ⊢ <;> linarith
  rw [r,neg_neg]

/-- **On a mirror-odd, translation invariant block the window sees only `E`.** -/
theorem windowSq_le {φ : Face M → Fin (n+1) → Fin (n+1) → ℝ}
    (h : ∀ k j l,∑ i,φ k j i*φ k l i=if j=l then 1 else 0) (hφ : ∀ k,φ (-k)=φ k)
    {θ : Face M → Fin (n+1) → ℝ} (hθ : ∀ k,θ (-k)=θ k) (θs : ℝ)
    (par : ∀ k j,∃ σ : ℝ,σ^2=1 ∧ ∀ i,φ k j (Fin.rev i)=σ*φ k j i)
    {Z : Matrix (Site n M) (Site n M) ℝ} (hT : TranslInv Z) (hZ : ∀ s t,Z (mirrorSite s) (mirrorSite t)=-Z s t) :
    windowSq φ θ θs Z ≤ (M:ℝ)^4*hsN (winSite φ θ θs Z)^2 := by
  classical
  rw [hsN_sq,← mode_parseval h,modeCoef_winSite h hφ hθ]
  unfold windowSq
  refine sum_le_sum fun α _ => sum_le_sum fun β _ => ?_
  split_ifs with w
  · by_cases p : winPair θ θs α β
    · simp [winCoef,winMask,p]
    · have z : modeCoef φ Z α β=0 := by
        by_cases e1 : α.1=β.1
        · have e2 : α.2=β.2 := by
            by_contra e2; exact p ⟨e1,e2,w.1.1,w.1.2,w.2.1,w.2.2⟩
          have : α=β := Prod.ext e1 e2
          subst this
          obtain ⟨σ,hσ,hp⟩ := par α.1 α.2
          exact modeCoef_mirror hZ hσ hp
        · exact modeCoef_transl hT φ e1
      rw [z,norm_zero]; exact le_trans (by norm_num) (sq_nonneg _)
  · positivity

theorem pick_winE (φ : Face M → Fin (n+1) → Fin (n+1) → ℝ) (θ : Face M → Fin (n+1) → ℝ) (θs : ℝ)
    (Y : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) (a b : Fin 2) :
    pickBlock (winE φ θ θs Y) a b=winSite φ θ θs (pickBlock (oppPart Y) a b) := by
  fin_cases a <;> fin_cases b
  · rfl
  · rfl
  · show -winSite φ θ θs (rotPart Y)=winSite φ θ θs (-rotPart Y)
    rw [← neg_one_smul ℝ (rotPart Y),winSite_smul,neg_one_smul]
  · rfl

theorem eNorm_blocks (φ : Face M → Fin (n+1) → Fin (n+1) → ℝ) (θ : Face M → Fin (n+1) → ℝ) (θs : ℝ)
    (Y : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) :
    (M:ℝ)^4*eNormSq φ θ θs Y=∑ a : Fin 2,∑ b : Fin 2,windowSq φ θ θs (pickBlock (oppPart Y) a b) := by
  have M4 : (M:ℝ)^4 ≠ 0 := by
    have : (M:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne M
    positivity
  obtain ⟨t1,t2,t3,t4⟩ := toBlocks_pick (oppPart Y)
  unfold eNormSq
  rw [t1,t2,t3,t4,← mul_assoc,mul_inv_cancel₀ M4,one_mul]
  simp only [Fin.sum_univ_two]; ring

/-- **On the sector, `‖EY‖` bounds the window norm of Lemma le:inner-band.** -/
theorem eNorm_sector {φ : Face M → Fin (n+1) → Fin (n+1) → ℝ}
    (h : ∀ k j l,∑ i,φ k j i*φ k l i=if j=l then 1 else 0) (hφ : ∀ k,φ (-k)=φ k)
    {θ : Face M → Fin (n+1) → ℝ} (hθ : ∀ k,θ (-k)=θ k) (θs : ℝ)
    (par : ∀ k j,∃ σ : ℝ,σ^2=1 ∧ ∀ i,φ k j (Fin.rev i)=σ*φ k j i)
    {Y : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ} (hY : SectorSym Y) :
    eNormSq φ θ θs Y ≤ hsN (winE φ θ θs Y)^2 := by
  have M4 : (0:ℝ)<(M:ℝ)^4 := by
    have : (0:ℝ)<M := by exact_mod_cast NeZero.pos M
    positivity
  have hO := sector_oppPart hY
  have blk (a b : Fin 2) :
      windowSq φ θ θs (pickBlock (oppPart Y) a b) ≤ (M:ℝ)^4*hsN (pickBlock (winE φ θ θs Y) a b)^2 := by
    rw [pick_winE]
    exact windowSq_le h hφ hθ θs par (sector_pick_transl hO a b) (sector_pick_mirror hO a b)
  refine le_of_mul_le_mul_left ?_ M4
  rw [eNorm_blocks,hsN_pick_sq,Finset.mul_sum]
  refine sum_le_sum fun a _ => ?_
  rw [Finset.mul_sum]
  exact sum_le_sum fun b _ => blk a b

/-! ### The window norm is a square seminorm -/

theorem windowSq_le_hs {φ : Face M → Fin (n+1) → Fin (n+1) → ℝ}
    (h : ∀ k j l,∑ i,φ k j i*φ k l i=if j=l then 1 else 0) (θ : Face M → Fin (n+1) → ℝ) (θs : ℝ)
    (Z : Matrix (Site n M) (Site n M) ℝ) : windowSq φ θ θs Z ≤ (M:ℝ)^4*hsN Z^2 := by
  classical
  rw [hsN_sq,← mode_parseval h]
  unfold windowSq
  refine sum_le_sum fun α _ => sum_le_sum fun β _ => ?_
  split_ifs
  · exact le_rfl
  · positivity

theorem windowSq_add (φ : Face M → Fin (n+1) → Fin (n+1) → ℝ) (θ : Face M → Fin (n+1) → ℝ) (θs : ℝ)
    (Z Z' : Matrix (Site n M) (Site n M) ℝ) :
    windowSq φ θ θs (Z+Z') ≤ 2*windowSq φ θ θs Z+2*windowSq φ θ θs Z' := by
  classical
  unfold windowSq
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine sum_le_sum fun α _ => ?_
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine sum_le_sum fun β _ => ?_
  split_ifs
  · rw [modeCoef_add,Matrix.add_apply]
    have := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (modeCoef φ Z α β) (modeCoef φ Z' α β)) 2
    nlinarith [sq_nonneg (‖modeCoef φ Z α β‖-‖modeCoef φ Z' α β‖)]
  · simp

theorem eNorm_add (φ : Face M → Fin (n+1) → Fin (n+1) → ℝ) (θ : Face M → Fin (n+1) → ℝ) (θs : ℝ)
    (Y Y' : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) :
    eNormSq φ θ θs (Y+Y') ≤ 2*eNormSq φ θ θs Y+2*eNormSq φ θ θs Y' := by
  have M4 : (0:ℝ)<(M:ℝ)^4 := by
    have : (0:ℝ)<M := by exact_mod_cast NeZero.pos M
    positivity
  refine le_of_mul_le_mul_left ?_ M4
  rw [mul_add,mul_left_comm,mul_left_comm _ 2,eNorm_blocks,eNorm_blocks,eNorm_blocks,oppPart_add,
    Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine sum_le_sum fun a _ => ?_
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  exact sum_le_sum fun b _ => windowSq_add φ θ θs _ _

theorem eNorm_le_hs {φ : Face M → Fin (n+1) → Fin (n+1) → ℝ}
    (h : ∀ k j l,∑ i,φ k j i*φ k l i=if j=l then 1 else 0) (θ : Face M → Fin (n+1) → ℝ) (θs : ℝ)
    (Y : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) : eNormSq φ θ θs Y ≤ hsN Y^2 := by
  have M4 : (0:ℝ)<(M:ℝ)^4 := by
    have : (0:ℝ)<M := by exact_mod_cast NeZero.pos M
    positivity
  have o : hsN (oppPart Y)^2 ≤ hsN Y^2 := pow_le_pow_left₀ (hsN_nonneg _) (opp_le Y) 2
  refine le_of_mul_le_mul_left ?_ M4
  rw [eNorm_blocks]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left o M4.le)
  rw [hsN_pick_sq,Finset.mul_sum]
  refine sum_le_sum fun a _ => ?_
  rw [Finset.mul_sum]
  exact sum_le_sum fun b _ => windowSq_le_hs h θ θs _

/-! ### The chart -/

theorem chart_sub_le (A : Matrix (Site n M) (Site n M) ℝ) (Y : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) :
    hsN ((chartMat A)ᵀ*Y*chartMat A-Y) ≤ ‖A-1‖*(2+‖A‖)*hsN Y := by
  set c := chartMat A
  set F := c-1
  have hF : ‖F‖ ≤ ‖A-1‖ := by
    have : F=fromBlocks (A-1) 0 0 0 := by
      ext i j; cases i <;> cases j <;> simp [F,c,chartMat,Matrix.one_apply]
    rw [this]; exact upBlock_norm _
  have hFT : ‖Fᵀ‖ ≤ ‖A-1‖ := by rw [transpose_norm192]; exact hF
  have hc : ‖c‖ ≤ 1+‖A‖ := chartMat_norm A
  have e : cᵀ*Y*c-Y=Fᵀ*Y*c+Y*F := by
    simp only [F,transpose_sub,transpose_one,Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one]; abel
  rw [e]
  refine (hsN_add _ _).trans ?_
  have a0 : 0 ≤ ‖A-1‖ := norm_nonneg _
  have m1 : hsN (Fᵀ*Y*c) ≤ ‖A-1‖*hsN Y*(1+‖A‖) := by
    calc hsN (Fᵀ*Y*c) ≤ hsN (Fᵀ*Y)*‖c‖ := hsN_mul_right _ _
      _ ≤ (‖Fᵀ‖*hsN Y)*‖c‖ := mul_le_mul_of_nonneg_right (hsN_mul_left _ _) (norm_nonneg _)
      _ ≤ (‖A-1‖*hsN Y)*(1+‖A‖) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hFT (hsN_nonneg _)) hc (norm_nonneg _) (mul_nonneg a0 (hsN_nonneg _))
  have m2 : hsN (Y*F) ≤ hsN Y*‖A-1‖ :=
    (hsN_mul_right _ _).trans (mul_le_mul_of_nonneg_left hF (hsN_nonneg _))
  nlinarith [hsN_nonneg Y]

/-- **The window norm of the charted sector coefficient.** -/
theorem eNorm_chart {φ : Face M → Fin (n+1) → Fin (n+1) → ℝ}
    (h : ∀ k j l,∑ i,φ k j i*φ k l i=if j=l then 1 else 0) (hφ : ∀ k,φ (-k)=φ k)
    {θ : Face M → Fin (n+1) → ℝ} (hθ : ∀ k,θ (-k)=θ k) (θs : ℝ)
    (par : ∀ k j,∃ σ : ℝ,σ^2=1 ∧ ∀ i,φ k j (Fin.rev i)=σ*φ k j i)
    (A : Matrix (Site n M) (Site n M) ℝ)
    {Y : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ} (hY : SectorSym Y) :
    eNormSq φ θ θs ((chartMat A)ᵀ*Y*chartMat A) ≤
      2*hsN (winE φ θ θs Y)^2+2*(‖A-1‖*(2+‖A‖)*hsN Y)^2 := by
  have e : (chartMat A)ᵀ*Y*chartMat A=Y+((chartMat A)ᵀ*Y*chartMat A-Y) := by abel
  rw [e]
  refine (eNorm_add φ θ θs _ _).trans ?_
  have s1 := eNorm_sector h hφ hθ θs par hY
  have s2 := (eNorm_le_hs h θ θs ((chartMat A)ᵀ*Y*chartMat A-Y)).trans
    (pow_le_pow_left₀ (hsN_nonneg _) (chart_sub_le A Y) 2)
  linarith

end
end SlabHeat3D.EulerSum
