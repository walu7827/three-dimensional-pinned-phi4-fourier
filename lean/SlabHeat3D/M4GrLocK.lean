import SlabHeat3D.M4GrLocH

/-!
# M4, le:gr-loc, second line: the equal-time kernel, open slab against the torus

growing.tex le:gr-loc: "After the cut, the mass difference costs `C(1+T)^Cε` ... The cut bonds
are treated as in Lemma gr-shift: far columns by the exponential estimate, near columns by
bounded entries ... Hence the cut open-slab operators and the sampled infinite-lattice ones differ
on `Z` by `n^{-1/32+o(1)}`." For the returns this is `ret_int`; here the equal-time kernel `K_q`.

`K_q(A)=X(A)k(A)` with `X(A)=(rows A)^Tb` and `k(A)` the equal-time return (`kq_eq`), so the
difference splits into the return difference (`ret_leg` at `t=0`), the mass step
`U^{-1}-U_0^{-1}` and the face step `U_0^{-1}-K_{per}^{-1/2}`, the last split into far columns
(`far_entryF`, the face decay `face_inv_exp` and the torus locality `kernel_loc`) and near layers.
-/

namespace SlabHeat3D
open Finset Matrix Tensor EulerSum FiniteMin ProdBasis MeasureTheory Set
open scoped ComplexConjugate Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

theorem momT_mul_tr : (momT : Matrix I J ℝ)*(momT : Matrix I J ℝ)ᵀ=(1 : Matrix I I ℝ) := by
  ext i k
  simp only [mul_apply,transpose_apply,momT,one_apply,ite_mul,one_mul,zero_mul]
  rw [Fintype.sum_sum_type]
  simp

theorem kq_eq (A : Matrix I I ℝ) (E : Matrix J J ℝ) :
    kernel205 A E false=((rowsF A)ᵀ*momT)*kerM A E := by
  unfold kernel205 kerM
  rw [srr_false,srr_true,line205_eq]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (momT : Matrix I J ℝ) (momT : Matrix I J ℝ)ᵀ,momT_mul_tr,Matrix.one_mul]
  rfl

theorem oneLeg_zero (U : Matrix I I ℝ) : oneLegMat U 0=1 := by
  ext b c
  simp only [oneLegMat,one_apply]
  have z : oneCoefficientFlow U 0 (Pi.single c 1)=Pi.single c 1 := by simp [oneCoefficientFlow]
  rw [z]
  by_cases h : b=c
  · subst h; simp
  · simp [h]

theorem perMat_one (ν : ℝ) : perMat ν n M 0=1 := by
  ext b c; rw [perMat_zero,one_apply]

/-- The open-slab equal-time kernel as reading rows times the equal-time return. -/
theorem kq_open (U : Matrix I I ℝ) :
    kernel197 U 0 false=((rowsF U⁻¹)ᵀ*momT)*retM U⁻¹ (oneLegMat U 0) := by
  rw [kernel_eq205,show propMatrix192 U 0=oneLegMat U 0 from rfl,kq_eq,retM,oneLeg_zero,
    transpose_one,Matrix.mul_one]

theorem kq_per {ν : ℝ} (hν : 0<ν) :
    periodicKernel205 (n:=n) (M:=M) ν 0 false=((rowsF (bareRoot ν n M)⁻¹)ᵀ*momT)*retM (bareRoot ν n M)⁻¹ (perMat ν n M 0) := by
  rw [periodicKernel205,rot_transpose hν,kq_eq,retM,perMat_one,transpose_one,Matrix.mul_one]

theorem xF_sub (A B : Matrix I I ℝ) :
    (rowsF A)ᵀ*(momT : Matrix I J ℝ)-(rowsF B)ᵀ*momT=(rowsF (A-B))ᵀ*momT := by
  rw [← rowsF_sub,transpose_sub,Matrix.sub_mul]

theorem xF_norm (A : Matrix I I ℝ) : ‖(rowsF A)ᵀ*(momT : Matrix I J ℝ)‖ ≤ ‖A‖ := by
  have h1 : ‖(rowsF A)ᵀ‖ ≤ ‖A‖ := by rw [opn_tr]; exact rowsF_norm A
  have h2 : ‖(momT : Matrix I J ℝ)‖ ≤ 1 := momT_norm
  calc ‖(rowsF A)ᵀ*(momT : Matrix I J ℝ)‖ ≤ ‖(rowsF A)ᵀ‖*‖(momT : Matrix I J ℝ)‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ ‖A‖*1 := mul_le_mul h1 h2 (norm_nonneg _) (norm_nonneg _)
    _ = _ := mul_one _

theorem xF_entry {X : Matrix I I ℝ} {L s : ℝ} (hL : 0 ≤ L) (hX : ∀ x y,|X x y| ≤ L*Real.exp (-s*faceDist x y))
    (b w : J) : |((rowsF X)ᵀ*(momT : Matrix I J ℝ)) b w| ≤ L*Real.exp (-s*faceDist (jSite b) (jSite w)) := by
  rw [mul_apply]
  rcases w with w|w
  · simp only [transpose_apply,momT,reduceCtorEq,if_false,mul_zero,sum_const_zero,abs_zero]; positivity
  · rw [Finset.sum_eq_single w]
    · simp only [transpose_apply,momT,if_true,mul_one]
      rcases b with b|b
      · simp only [rowsF,energyPositionRow,Sum.elim_inl,jSite,Sum.elim_inr,id]
        rw [faceDist_symm]; exact hX w b
      · simp only [rowsF,energyPositionRow,Sum.elim_inr,abs_zero]; positivity
    · intro k _ hk
      simp only [transpose_apply,momT,Sum.inr.injEq]
      rw [if_neg (Ne.symm hk),mul_zero]
    · simp

/-- **The equal-time kernel, open slab against the torus, on one leg** (growing.tex le:gr-loc):
mass step `O(ε)`, far columns exponentially small, near layers by their masses. -/
theorem Kq_leg {ν : ℝ} (hν : 0<ν) :
    ∃ A1 A2 Q c : ℝ,0 ≤ A1 ∧ 0 ≤ A2 ∧ 0 ≤ Q ∧ 0<c ∧ ∀ (n M : ℕ) [NeZero M] {ε : ℝ} (hε : 0≤ε) (hs : 3*ε<ν^4)
      (R : ℕ) {j : ℕ} (i : Fin j) (W : Ten (SlabCoord (Site n M)) j),
      ‖legOp (kernel197 (hartreeEnergyRoot n M hν zero_le_one hε hs) 0 false-periodicKernel205 (n:=n) (M:=M) ν 0 false) i W‖ ≤
        (A1*rootShiftC ν ε+Q*Real.exp (-c*R))*‖W‖+A2*∑ l ∈ nearSet (n:=n) R,‖legOp (layerP (M:=M) l) i W‖ := by
  obtain ⟨K,c,Q,hK,hc,hQ,hret⟩ := ret_leg hν
  obtain ⟨s,hs0,Lf,hLf,hface⟩ := face_inv_exp hν
  obtain ⟨tV,htV,LV,hLV,hV⟩ := inv_root_decay hν
  set τ := min (s/4) (tV/16/2)
  have hτ : 0<τ := lt_min (by positivity) (by positivity)
  set Nt := 4*(1+1/τ)*(2*(1+1/τ))^2
  have hNt : 0 ≤ Nt := by positivity
  have hk := kC_nonneg hLV.le htV
  set Qp := kC LV tV*1^3
  have hQp : 0 ≤ Qp := by positivity
  set a := 1/ν
  have ha : 0 ≤ a := by positivity
  refine ⟨a*(6*a^7+4*a^6)+a^2*a^6,a*(2*a^6)+2*a*a^6,a*Q+2*(Lf*(2*Nt)*Qp)*Nt,min c τ,by positivity,by positivity,
    by positivity,lt_min hc hτ,?_⟩
  intro n M _ ε hε hs R j i W
  set U := hartreeEnergyRoot n M hν zero_le_one hε hs
  set F0 := freeRoot n M hν
  set V := bareRoot ν n M
  set kU := retM U⁻¹ (oneLegMat U 0)
  set kV := retM V⁻¹ (perMat ν n M 0)
  set XU := (rowsF U⁻¹)ᵀ*(momT : Matrix (Site n M) (SlabCoord (Site n M)) ℝ)
  set XV := (rowsF V⁻¹)ᵀ*(momT : Matrix (Site n M) (SlabCoord (Site n M)) ℝ)
  set XF := (rowsF F0⁻¹)ᵀ*(momT : Matrix (Site n M) (SlabCoord (Site n M)) ℝ)
  have hrC : 0 ≤ rootShiftC ν ε := by unfold rootShiftC; positivity
  set S := ∑ l ∈ nearSet (n:=n) R,‖legOp (layerP (M:=M) l) i W‖
  have hS : 0 ≤ S := sum_nonneg fun _ _ => norm_nonneg _
  have hW := norm_nonneg W
  have ed : kernel197 U 0 false-periodicKernel205 (n:=n) (M:=M) ν 0 false=
      XU*(kU-kV)+(XU-XF)*kV+(XF-XV)*kV := by
    rw [kq_open,kq_per hν]; simp only [Matrix.mul_sub,Matrix.sub_mul]; abel
  rw [ed,legOp_add,legOp_add,ContinuousLinearMap.add_apply,ContinuousLinearMap.add_apply]
  have hkV : ‖kV‖ ≤ a^6 := by
    refine (ret_norm _ _).trans ?_
    calc (‖V⁻¹‖^2*‖perMat ν n M 0‖)^3*‖perMat ν n M 0‖ ≤ (a^2*1)^3*1 := by
          gcongr
          · exact bare_inv_norm hν
          · exact perMat_norm hν 0
          · exact perMat_norm hν 0
      _ = _ := by ring
  -- the return difference
  have t1 : ‖legOp (XU*(kU-kV)) i W‖ ≤ a*(((6*a^7+4*a^6)*rootShiftC ν ε+Q*Real.exp (-c*R))*‖W‖+2*a^6*S) := by
    rw [← legOp_mul,ContinuousLinearMap.comp_apply]
    refine (legOp_opn _ i _).trans (mul_le_mul ((xF_norm _).trans (hinv_norm hν hε hs)) ?_ (norm_nonneg _) ha)
    have := hret n M hε hs le_rfl R i W
    simp only [add_zero,mul_one,zero_mul,Real.exp_zero] at this
    exact this
  -- the mass step
  have t2 : ‖legOp ((XU-XF)*kV) i W‖ ≤ a^2*rootShiftC ν ε*a^6*‖W‖ := by
    refine (legOp_opn _ i W).trans (mul_le_mul_of_nonneg_right ((Matrix.l2_opNorm_mul _ _).trans ?_) hW)
    rw [xF_sub]
    exact mul_le_mul ((xF_norm _).trans (hinv_diff_norm hν hε hs)) hkV (norm_nonneg _) (by positivity)
  -- the face step
  have t3 : ‖legOp ((XF-XV)*kV) i W‖ ≤ 2*(Lf*(2*Nt)*Qp*Real.exp (-τ*R))*Nt*‖W‖+2*a*a^6*S := by
    refine (legOp_split _ R i W).trans (add_le_add (mul_le_mul_of_nonneg_right ?_ hW)
      (mul_le_mul_of_nonneg_right ?_ hS))
    · have hP : TLoc coordSite coordSite kV Qp (tV/16) := by
        have h := kernel_loc hLV.le zero_le_one htV (fun i j => hV n M i j) (one_tloc htV.le) true
        simp only [kV,perMat_one,retM,transpose_one,Matrix.mul_one,← kernel205_true]
        exact h
      have hF : ∀ b w,|(XF-XV) b w| ≤ Lf*Real.exp (-s*faceDist (jSite b) (jSite w)) := by
        rw [xF_sub]; exact xF_entry hLf.le (hface n M)
      have hent := far_entryF hs0 hLf.le (by positivity) hQp hP hF R
      refine opn_of_en _ (by positivity) fun v => (face_schur hτ (by positivity) _ hent v).trans (le_of_eq ?_)
      ring
    · rw [xF_sub]
      refine (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul ((xF_norm _).trans ?_) hkV (norm_nonneg _) (by positivity))
      refine (norm_sub_le _ _).trans ?_
      have h1 : ‖F0⁻¹‖ ≤ a := hinv_norm hν le_rfl (zero_stiff hν)
      have h2 : ‖V⁻¹‖ ≤ a := bare_inv_norm hν
      linarith
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add t1 t2)) t3).trans ?_)
  have e1 : Real.exp (-c*R) ≤ Real.exp (-(min c τ)*R) :=
    Real.exp_le_exp.2 (by have := min_le_left c τ; have : (0:ℝ) ≤ R := Nat.cast_nonneg _; nlinarith)
  have e2 : Real.exp (-τ*R) ≤ Real.exp (-(min c τ)*R) :=
    Real.exp_le_exp.2 (by have := min_le_right c τ; have : (0:ℝ) ≤ R := Nat.cast_nonneg _; nlinarith)
  have hE := (Real.exp_pos (-(min c τ)*R)).le
  have q1 : 0 ≤ a*Q*‖W‖ := by positivity
  have q2 : 0 ≤ 2*(Lf*(2*Nt)*Qp)*Nt*‖W‖ := by positivity
  nlinarith [mul_le_mul_of_nonneg_left e1 q1,mul_le_mul_of_nonneg_left e2 q2]

/-! ### Diagonal multipliers in norm -/

theorem multM_sub (σ τ : SlabGrid n M × Bool → ℂ) : multM (n:=n) (M:=M) (σ-τ)=multM σ-multM τ := by
  ext x y; simp only [multM,sub_apply,Pi.sub_apply,sub_mul,sum_sub_distrib,Complex.sub_re]

theorem mult_cSum_norm {σ : SlabGrid n M × Bool → ℂ} (hσ : ∀ β,σ (flipB β)=conj (σ β)) {s : ℝ} (hs0 : 0 ≤ s)
    (hs : ∀ β,‖σ β‖ ≤ s) {j : ℕ} (Z : Ten J j) : ‖cSum (multM σ) Z‖ ≤ j*s*‖Z‖ := by
  have h2 : ‖cSum (multM σ) Z‖^2 ≤ (j*s*‖Z‖)^2 := by
    rw [mul_pow,tparseval pe_orth pe_compl Z,tparseval pe_orth pe_compl,mul_sum]
    refine sum_le_sum fun α _ => ?_
    rw [tcoef_mult hσ,norm_mul,mul_pow]
    gcongr
    refine (norm_sum_le _ _).trans ?_
    refine (sum_le_sum fun i _ => hs (α i)).trans (le_of_eq ?_)
    simp
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h2

/-! ### The open-slab cut -/

/-- `B_loc=6K_q-T_ret`, both cut at `T` (growing.tex le:gr-loc). -/
def Bloc (U : Matrix I I ℝ) (T : ℝ) : Matrix J J ℝ :=
  (6:ℝ) • kernel197 U 0 false-(6:ℝ) • ∫ t in Icc (0:ℝ) T,returnMatrix203 U t

theorem cut_Bloc {ν : ℝ} (hν : 0<ν) (U : Matrix I I ℝ) (T : ℝ) :
    periodicCut205 (n:=n) (M:=M) ν T-Bloc U T=
      (6:ℝ) • (∫ t in Icc (0:ℝ) T,(returnMatrix203 U t-periodicReturn205 (n:=n) (M:=M) ν t))-
        (6:ℝ) • (kernel197 U 0 false-periodicKernel205 (n:=n) (M:=M) ν 0 false) := by
  rw [integral_sub (return_cont203 U).integrableOn_Icc (periodic_cont205 hν).integrableOn_Icc]
  unfold periodicCut205 Bloc
  simp only [smul_sub]
  abel

theorem cSum_add3 (X Y W : Matrix J J ℝ) {j : ℕ} (Z : Ten J j) :
    cSum (X-Y+W) Z=cSum X Z-cSum Y Z+cSum W Z := by
  simp only [cSum,ContinuousLinearMap.sum_apply,legOp_add,legOp_sub',ContinuousLinearMap.add_apply,
    ContinuousLinearMap.sub_apply,sum_add_distrib,sum_sub_distrib]

theorem cSum_leg_le (X : Matrix J J ℝ) {j : ℕ} (Z : Ten J j) : ‖cSum X Z‖ ≤ ∑ i,‖legOp X i Z‖ := by
  simp only [cSum,ContinuousLinearMap.sum_apply]; exact norm_sum_le _ _

/-- **le:gr-loc, second line (the cut part)**: in a weak pairing `φ` (`φ=⟨x,O_j·⟩`), with the
gr-weak input `|φ(𝖢_jY)|≤δ‖Y‖`, the open-slab cut `B_loc` and `D_T` differ by the polarization
diagonal error, the commutator part paid through `𝖢_j` (`comm_pair`, `drift_P`), and the
open/torus comparison (`Kq_leg`, `ret_int`). Together with `gr_shift_second`
(`𝒫_j` against `D_T`) this is the second line. -/
theorem gr_loc_second {ν : ℝ} (hν : 0<ν) :
    ∃ A1 A2 Qk ck K c' Q' CH κ τ cE cF : ℝ,0 ≤ A1 ∧ 0 ≤ A2 ∧ 0 ≤ Qk ∧ 0<ck ∧ 0 ≤ K ∧ 0<c' ∧ 0 ≤ Q' ∧
      0 ≤ CH ∧ 0 ≤ κ ∧ 0<τ ∧ 0 ≤ cE ∧ 0 ≤ cF ∧
      ∀ (n M : ℕ) [NeZero M] {ε : ℝ} (hε : 0≤ε) (hs : 3*ε<ν^4) {T : ℝ},0 ≤ T → ∀ {N : ℕ},2*N<n+1 → 2*N<M →
      ∀ (R : ℕ) {j : ℕ} (Z : Ten (SlabCoord (Site n M)) j) {m : ℝ},(∀ i l,‖legOp (layerP (M:=M) l) i Z‖ ≤ m) →
      ∀ (φ : Ten (SlabCoord (Site n M)) j →L[ℝ] ℝ) {cφ δ : ℝ},(∀ W,|φ W| ≤ cφ*‖W‖) →
      (∀ Y,|φ (cSum (energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs))ᵀ Y)| ≤ δ*‖Y‖) →
      0 ≤ δ → 0 ≤ cφ →
      let U := hartreeEnergyRoot n M hν zero_le_one hε hs
      let G := (3/ν+3*T)*((1/ν^2)^3+cubeErr ν T N)/(2*ν)
      let a := 1/ν
      |φ (cSum (DT (n:=n) (M:=M) ν T) Z-cSum (Bloc U T) Z)| ≤
        cφ*(j*((3/ν+3*T)*cubeErr ν T N)*‖Z‖)+
        (j*(δ*(G*‖Z‖))+cφ*(j*(G*‖cSum (perGen ν n M) Z-cSum (energyDriftMatrix U)ᵀ Z‖+
            G*(cE*Real.exp (-τ*R)*‖Z‖+(2*R+2)*(cF*m)+rootShiftC ν ε*‖Z‖)+
            (cE*(CH*(1+T)*Real.exp (4*T*κ))*Real.exp (-τ*R)*‖Z‖+(2*R+2)*(cF*(G*m))+rootShiftC ν ε*(G*‖Z‖))))+
          j*(cφ*(G*‖cSum (perGen ν n M) Z‖)))+
        cφ*(j*(6*(T*(((6*a^7+4*a^6)*rootShiftC ν ε*(1+T)+Q'*Real.exp (T*K)*(1+T)*Real.exp (-c'*R))*‖Z‖+
            2*a^6*((2*R+2)*m)))+6*((A1*rootShiftC ν ε+Qk*Real.exp (-ck*R))*‖Z‖+A2*((2*R+2)*m)))) := by
  obtain ⟨A1,A2,Qk,ck,hA1,hA2,hQk,hck,hKq⟩ := Kq_leg hν
  obtain ⟨K,c',Q',hK,hc',hQ',hri⟩ := ret_int hν
  obtain ⟨CH,κ,μH,hCH,hκ,hμH,hHl⟩ := Hm_loc hν
  obtain ⟨τ,cE,cF,hτ,hcE,hcF,hdr⟩ := drift_P hν hμH
  refine ⟨A1,A2,Qk,ck,K,c',Q',CH,κ,τ,cE,cF,hA1,hA2,hQk,hck,hK,hc',hQ',hCH,hκ,hτ,hcE,hcF,?_⟩
  intro n M _ ε hε hs T hT N hn hM R j Z m hm φ cφ δ hφ hw hδ hc U G a
  set A := perGen ν n M
  set H := Hm (n:=n) (M:=M) ν T
  set Cm := (energyDriftMatrix U)ᵀ
  have hG : 0 ≤ G := by simp only [G,cubeErr]; positivity
  have hrC : 0 ≤ rootShiftC ν ε := by unfold rootShiftC; positivity
  have hnear : ∀ i,∑ l ∈ nearSet (n:=n) R,‖legOp (layerP (M:=M) l) i Z‖ ≤ (2*R+2)*m := by
    intro i
    have hm0 : 0 ≤ m := (norm_nonneg _).trans (hm i 0)
    refine (sum_le_sum fun l _ => hm i l).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast nearSet_card R) hm0
  -- the decomposition
  have eD : DT (n:=n) (M:=M) ν T-Bloc U T=multM (dsym ν T-dc ν T)-(A*H-H*A)+(periodicCut205 ν T-Bloc U T) := by
    rw [multM_sub,← DT_eq]
    have := cut_decomp (n:=n) (M:=M) hν T
    rw [sub_eq_iff_eq_add] at *
    rw [this]; abel
  rw [cSum_sub,eD,cSum_add3,map_add,map_sub]
  refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ?_ ?_)) ?_)
  · -- the polarization diagonal
    refine (hφ _).trans (mul_le_mul_of_nonneg_left (mult_cSum_norm ?_ (by simp only [cubeErr]; positivity) ?_ Z) hc)
    · intro β; rw [Pi.sub_apply,Pi.sub_apply,dsym_flip hν,dc_flip hν,map_sub]
    · intro β
      rw [Pi.sub_apply,norm_sub_rev]
      exact diag_rate hν hT hn hM β.1 β.2
  · -- the commutator
    have hH : ∀ (i : Fin j) (Y : Ten (SlabCoord (Site n M)) j),‖legOp H i Y‖ ≤ G*‖Y‖ :=
      fun i Y => Hm_leg_norm hν hT hn hM i Y
    have e : cSum (A*H-H*A) Z=∑ i,legOp (A*H-H*A) i Z := by simp [cSum]
    rw [e]
    refine (comm_pair φ hφ Cm A H hw hH hδ hc Z).trans ?_
    refine add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hc)) le_rfl
    refine (sum_le_sum fun i _ => hdr n M hε hs (by positivity) hG (hHl n M hT) R i Z (hH i) (hm i)).trans ?_
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  · -- open against torus
    refine (hφ _).trans (mul_le_mul_of_nonneg_left ((cSum_leg_le _ Z).trans ?_) hc)
    have b : ∀ i,‖legOp (periodicCut205 (n:=n) (M:=M) ν T-Bloc U T) i Z‖ ≤
        6*(T*(((6*a^7+4*a^6)*rootShiftC ν ε*(1+T)+Q'*Real.exp (T*K)*(1+T)*Real.exp (-c'*R))*‖Z‖+
          2*a^6*((2*R+2)*m)))+6*((A1*rootShiftC ν ε+Qk*Real.exp (-ck*R))*‖Z‖+A2*((2*R+2)*m)) := by
      intro i
      rw [cut_Bloc hν,legOp_sub',legOp_smul,legOp_smul,ContinuousLinearMap.sub_apply,
        ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply]
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<6)]
        refine mul_le_mul_of_nonneg_left ((hri n M hε hs hT R i Z).trans ?_) (by norm_num)
        refine mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hnear i) (by positivity))) hT
      · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<6)]
        refine mul_le_mul_of_nonneg_left ((hKq n M hε hs R i Z).trans ?_) (by norm_num)
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hnear i) hA2)
    refine (sum_le_sum fun i _ => b i).trans ?_
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

end

end SlabHeat3D
