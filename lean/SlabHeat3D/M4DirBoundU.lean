import SlabHeat3D.M4DirSymNorm

/-!
# M4: le:dir-boundary with its constant uniform in the slab

directional.tex, le:dir-boundary: "For every `δ_b>0` there are a bounded self-adjoint `H_b` … and
`C_b`", with `C_b` a fixed constant (eq:dir-S chooses a fixed `τ` with `τC_b≤\frac12`). The
construction of `dir_boundary` gives `C_b` as an explicit function of `q` and `δ` only (`bdC`), so
the constant is the same on every slab; `H_b` depends on the slab.
-/

namespace SlabHeat3D.FiniteMin
open ContinuousLinearMap

/-- The constant of le:dir-boundary, from the induction. -/
noncomputable def bdC : ℕ → ℝ → ℝ
  | 0,_ => 1
  | q+1,δ => bdC q (2*(min δ 1/4))+(1+2*(min δ 1/4))*(bdC q (2*(min δ 1/4))/(2*(min δ 1/4)))

theorem bdC_nonneg : ∀ (q : ℕ) (δ : ℝ),0<δ → 0 ≤ bdC q δ
  | 0,_,_ => by simp [bdC]
  | q+1,δ,hδ => by
    have hm : (0:ℝ) < min δ 1/4 := div_pos (lt_min hδ one_pos) (by norm_num)
    have := bdC_nonneg q (2*(min δ 1/4)) (by positivity)
    simp only [bdC]
    positivity

/-- A norm bound for the `H_b` of the induction, from `‖B‖≤β`. -/
noncomputable def bdH : ℕ → ℝ → ℝ → ℝ
  | 0,_,_ => 0
  | q+1,δ,β => bdH q (2*(min δ 1/4)) β+(1+2*(min δ 1/4))*(2*β^(2*q+1)+(1/(2*(min δ 1/4)))*bdH q (2*(min δ 1/4)) β)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
local notation "⟪" x ", " y "⟫" => @inner ℝ _ _ x y

theorem projCLM_norm_le (G : V →L[ℝ] V) (hG : adjoint G=G) (hGG : G*G=G) : ‖G‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  have e : ‖G x‖^2=⟪x, G x⟫ := by
    rw [← real_inner_self_eq_norm_sq]
    have := ContinuousLinearMap.adjoint_inner_right G x (G x)
    rw [hG] at this
    rw [← this]
    change ⟪x, (G*G) x⟫=_
    rw [hGG]
  have cs := real_inner_le_norm x (G x)
  rw [← e] at cs
  rcases eq_or_lt_of_le (norm_nonneg (G x)) with h|h
  · rw [← h]; positivity
  · nlinarith

theorem pow_norm_le (B : V →L[ℝ] V) {β : ℝ} (hβ0 : 0 ≤ β) (hβ : ‖B‖ ≤ β) : ∀ l : ℕ,‖B^l‖ ≤ β^l
  | 0 => by rw [pow_zero,pow_zero]; exact ContinuousLinearMap.norm_id_le
  | l+1 => by
    rw [pow_succ,pow_succ]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (pow_norm_le B hβ0 hβ l) hβ (norm_nonneg _) (pow_nonneg hβ0 _))

theorem faceH_norm (G B : V →L[ℝ] V) (hG : adjoint G=G) (hGG : G*G=G) {β : ℝ} (hβ0 : 0 ≤ β) (hβ : ‖B‖ ≤ β)
    (l : ℕ) : ‖faceH G B l‖ ≤ β^(2*l+1) := by
  have g := projCLM_norm_le G hG hGG
  have p1 := pow_norm_le B hβ0 hβ l
  have p2 := pow_norm_le B hβ0 hβ (l+1)
  have a1 : ‖adjoint (B^l)‖ ≤ β^l := by rw [ContinuousLinearMap.adjoint.norm_map]; exact p1
  have a2 : ‖adjoint (B^(l+1))‖ ≤ β^(l+1) := by rw [ContinuousLinearMap.adjoint.norm_map]; exact p2
  have m : ∀ (X Y Z : V →L[ℝ] V) (x z : ℝ),‖X‖ ≤ x → ‖Z‖ ≤ z → 0 ≤ x → 0 ≤ z → ‖X*Y*Z‖ ≤ x*‖Y‖*z := by
    intro X Y Z x z hx hz hx0 hz0
    refine (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right hx (norm_nonneg _))) hz (norm_nonneg _) (by positivity))
  have q1 := m _ G _ _ _ a1 p2 (pow_nonneg hβ0 _) (pow_nonneg hβ0 _)
  have q2 := m _ G _ _ _ a2 p1 (pow_nonneg hβ0 _) (pow_nonneg hβ0 _)
  unfold faceH
  rw [norm_smul]
  have e : β^(2*l+1)=β^l*β^(l+1) := by rw [← pow_add]; ring_nf
  have h1 : β^l*‖G‖*β^(l+1) ≤ β^(2*l+1) := by
    rw [e]; have : 0 ≤ β^l*β^(l+1) := by positivity
    nlinarith [norm_nonneg G]
  have h2 : β^(l+1)*‖G‖*β^l ≤ β^(2*l+1) := by
    rw [e]; have : 0 ≤ β^l*β^(l+1) := by positivity
    nlinarith [norm_nonneg G]
  have := norm_add_le (adjoint (B^l)*G*B^(l+1)) (adjoint (B^(l+1))*G*B^l)
  have h12 : ‖(1/2:ℝ)‖=1/2 := by norm_num
  rw [h12]
  linarith

theorem dir_boundary_u (G B : V →L[ℝ] V) (hG : adjoint G=G) (hGG : G*G=G) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ : ‖B‖ ≤ β) (q : ℕ) :
    ∀ δ>0,∃ H,‖H‖ ≤ bdH q δ β ∧ ∀ y,∑ l ∈ Finset.range (q+1),‖faceP G B l y‖^2 ≤
      bdC q δ*‖faceP G B 0 y‖^2+δ*‖faceP G B (q+1) y‖^2+dB B H y := by
  induction q with
  | zero =>
    intro δ hδ
    refine ⟨0,by simp [bdH],fun y => ?_⟩
    simp only [bdC]
    rw [dB_zero,Finset.sum_range_one]
    nlinarith [sq_nonneg ‖faceP G B 1 y‖]
  | succ q ih =>
    intro δ hδ
    set d := min δ 1/4 with hd
    have hd0 : 0<d := by positivity
    have hd1 : d ≤ 1/4 := by rw [hd]; have := min_le_right δ 1; linarith
    have hdδ : (1+2*d)*(2*d) ≤ δ := by
      have : d ≤ δ/4 := by rw [hd]; have := min_le_left δ 1; linarith
      nlinarith
    obtain ⟨H',hH',h'⟩ := ih (2*d) (by positivity)
    have hC' : 0 ≤ bdC q (2*d) := bdC_nonneg q (2*d) (by positivity)
    set C' := bdC q (2*d) with hC'd
    have eC : bdC (q+1) δ=C'+(1+2*d)*(C'/(2*d)) := by simp only [bdC,hC'd,hd]
    rw [eC]
    refine ⟨H'+(1+2*d) • ((2:ℝ) • faceH G B q+(1/(2*d)) • H'),?_,fun y => ?_⟩
    · have eH : bdH (q+1) δ β=bdH q (2*d) β+(1+2*d)*(2*β^(2*q+1)+(1/(2*d))*bdH q (2*d) β) := by
        simp only [bdH,hd]
      rw [eH]
      have fh := faceH_norm G B hG hGG hβ0 hβ q
      refine (norm_add_le _ _).trans (add_le_add hH' ?_)
      rw [norm_smul,Real.norm_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add ?_ ?_)) (by positivity)
      · rw [norm_smul,Real.norm_of_nonneg (by norm_num)]; linarith
      · rw [norm_smul,Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left hH' (by positivity)
    set A := ‖faceP G B (q+1) y‖^2
    have hS := h' y
    -- `A=⟨D_BH_q⟩-⟨P_q,P_{q+2}⟩`
    have hid := dB_face G B hG hGG q y
    have cross : -⟪faceP G B q y, faceP G B (q+2) y⟫ ≤
        d*‖faceP G B (q+2) y‖^2+1/(4*d)*‖faceP G B q y‖^2 := by
      have cs := abs_real_inner_le_norm (faceP G B q y) (faceP G B (q+2) y)
      have am : ‖faceP G B q y‖*‖faceP G B (q+2) y‖ ≤ d*‖faceP G B (q+2) y‖^2+1/(4*d)*‖faceP G B q y‖^2 := by
        have : 0 ≤ (2*d*‖faceP G B (q+2) y‖-‖faceP G B q y‖)^2/(4*d) := by positivity
        have e : (2*d*‖faceP G B (q+2) y‖-‖faceP G B q y‖)^2/(4*d)=
            d*‖faceP G B (q+2) y‖^2+1/(4*d)*‖faceP G B q y‖^2-‖faceP G B q y‖*‖faceP G B (q+2) y‖ := by
          field_simp; ring
        linarith
      linarith [neg_abs_le ⟪faceP G B q y, faceP G B (q+2) y⟫]
    have hPq : ‖faceP G B q y‖^2 ≤ ∑ l ∈ Finset.range (q+1),‖faceP G B l y‖^2 :=
      Finset.single_le_sum (f:=fun l => ‖faceP G B l y‖^2) (fun _ _ => sq_nonneg _) (Finset.mem_range.mpr (by omega))
    have hq4 : 1/(4*d)*‖faceP G B q y‖^2 ≤ 1/(4*d)*(C'*‖faceP G B 0 y‖^2+2*d*A+dB B H' y) :=
      mul_le_mul_of_nonneg_left (hPq.trans hS) (by positivity)
    have hA : A ≤ 2*dB B (faceH G B q) y+2*d*‖faceP G B (q+2) y‖^2+C'/(2*d)*‖faceP G B 0 y‖^2+
        1/(2*d)*dB B H' y := by
      have e : 1/(4*d)*(C'*‖faceP G B 0 y‖^2+2*d*A+dB B H' y)=
          C'/(4*d)*‖faceP G B 0 y‖^2+A/2+1/(4*d)*dB B H' y := by field_simp; ring
      rw [e] at hq4
      have e2 : C'/(2*d)=2*(C'/(4*d)) := by field_simp; ring
      have e3 : 1/(2*d)=2*(1/(4*d)) := by field_simp; ring
      rw [e2,e3]
      have : A=dB B (faceH G B q) y-⟪faceP G B q y, faceP G B (q+2) y⟫ := by
        change ‖faceP G B (q+1) y‖^2=_; linarith
      linarith
    rw [Finset.sum_range_succ,dB_add,dB_smul,dB_add,dB_smul,dB_smul]
    have h12 : (1+2*d)*A ≤ (1+2*d)*(2*dB B (faceH G B q) y+2*d*‖faceP G B (q+2) y‖^2+
        C'/(2*d)*‖faceP G B 0 y‖^2+1/(2*d)*dB B H' y) := mul_le_mul_of_nonneg_left hA (by positivity)
    have hδP : (1+2*d)*(2*d)*‖faceP G B (q+2) y‖^2 ≤ δ*‖faceP G B (q+2) y‖^2 :=
      mul_le_mul_of_nonneg_right hdδ (sq_nonneg _)
    change _+A ≤ _
    nlinarith

end SlabHeat3D.FiniteMin

namespace SlabHeat3D
open Finset Matrix EulerSum
open scoped Matrix.Norms.L2Operator
noncomputable section

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

/-- **le:dir-boundary on the slab with the uniform constant** `C_b=bdC q δ`. -/
theorem slab_boundary_u (hn : 0<n) (U : Matrix I I ℝ) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ : ‖(energyDriftMatrix U)ᵀ‖ ≤ β) (q : ℕ) {δ : ℝ} (hδ : 0<δ) :
    ∃ H : Matrix J J ℝ,Hᵀ=H ∧ ‖H‖ ≤ FiniteMin.bdH q δ β ∧ ∀ y : J → ℝ,
      ∑ l ∈ range (q+1),faceMom U y l^2 ≤ FiniteMin.bdC q δ*faceMom U y 0^2+δ*faceMom U y (q+1)^2+
        bil (((energyDriftMatrix U)ᵀ)ᵀ*H+H*(energyDriftMatrix U)ᵀ) y y := by
  set B := (energyDriftMatrix U)ᵀ
  set T := Matrix.toEuclideanCLM (n:=J) (𝕜:=ℝ)
  have hstar : ∀ A : Matrix J J ℝ,star (T A)=T Aᵀ := fun A => by
    have e := T.map_star' A
    change T (star A)=star (T A) at e
    rw [← e,star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial]
  have hG : ContinuousLinearMap.adjoint (T faceGamma)=T faceGamma := by
    rw [← ContinuousLinearMap.star_eq_adjoint,hstar,faceGamma_symm]
  have hGG : T faceGamma*T faceGamma=T faceGamma := by rw [← map_mul,faceGamma_idem hn]
  have hTB : ‖T B‖ ≤ β := by rw [Matrix.l2_opNorm_toEuclideanCLM]; exact hβ
  obtain ⟨Hc,hHc,h⟩ := FiniteMin.dir_boundary_u (T faceGamma) (T B) hG hGG hβ0 hTB q δ hδ
  set Hm := T.symm Hc
  have hHm : ‖Hm‖ ≤ FiniteMin.bdH q δ β := by
    have e : T Hm=Hc := by simp [Hm]
    rw [← Matrix.l2_opNorm_toEuclideanCLM,e]; exact hHc
  refine ⟨(1/2:ℝ) • (Hm+Hmᵀ),by rw [transpose_smul,transpose_add,transpose_transpose,add_comm],?_,fun y => ?_⟩
  · rw [norm_smul,Real.norm_of_nonneg (by norm_num)]
    have := norm_add_le Hm Hmᵀ
    rw [transpose_norm192] at this
    linarith
  have hp : ∀ l,FiniteMin.faceP (T faceGamma) (T B) l (WithLp.toLp 2 y)=
      WithLp.toLp 2 (faceGamma *ᵥ ((B^l) *ᵥ y)) := fun l => by
    simp only [FiniteMin.faceP,← map_pow,Matrix.toEuclideanCLM_toLp,T]
  have hd : FiniteMin.dB (T B) Hc (WithLp.toLp 2 y)=bil (Bᵀ*Hm+Hm*B) y y := by
    have e : Hc=T Hm := by simp [Hm]
    rw [FiniteMin.dB,e,← ContinuousLinearMap.star_eq_adjoint,hstar,← map_mul,← map_mul,← map_add,
      Matrix.inner_toEuclideanCLM,bil_dot]
  have hs : bil (Bᵀ*((1/2:ℝ) • (Hm+Hmᵀ))+((1/2:ℝ) • (Hm+Hmᵀ))*B) y y=bil (Bᵀ*Hm+Hm*B) y y := by
    have t : bil (Bᵀ*Hmᵀ+Hmᵀ*B) y y=bil (Bᵀ*Hm+Hm*B) y y := by
      rw [← bil_transpose]; congr 1
      rw [transpose_add,transpose_mul,transpose_mul,transpose_transpose,transpose_transpose,add_comm]
    rw [mul_smul_comm,smul_mul_assoc,← smul_add,bil_smul,mul_add,add_mul,
      show Bᵀ*Hm+Bᵀ*Hmᵀ+(Hm*B+Hmᵀ*B)=(Bᵀ*Hm+Hm*B)+(Bᵀ*Hmᵀ+Hmᵀ*B) by abel,bil_add,t]; ring
  have := h (WithLp.toLp 2 y)
  simp only [hp,hd] at this
  simp only [faceMom_eq,hs]
  simpa [pow_zero,one_mulVec] using this

variable {ι : Type}

set_option maxHeartbeats 4000000 in
/-- **le:dir-transport on one leg, with the whole weight** `S=I+τ(A_b-H_b+δ_b(B_1^{h_b})^TB_1^{h_b})`
(eq:dir-S): the face band of `sym_step` is paid by `band_pay` and le:dir-boundary (`slab_boundary_u`,
with its uniform constant), leaving `-n‖Γy‖²`:
`n⟨y,D_BSy⟩-τ⟨y,∂_tA_by⟩≤τ(⟨y,([v∂_xb]-[∂_tb])y⟩+tail+small+face)-n‖Γy‖²`. -/
theorem leg_transport {ν : ℝ} (hν : 0<ν) {e0 : ℝ} (he0 : 3*e0<ν^4) (he00 : 0 ≤ e0) (S : Finset ι) {T1 : ℝ}
    (T0 : ℝ) {c d : ι → ℝ × ℝ → ℝ} (hc : ∀ i,PieceSmooth T1 (c i) ∧ PieceSmooth T1 (d i)) (A : ℝ) (R : ℕ) :
    ∃ α σ Kt K0 Kf Cn : ℝ,0<α ∧ 0<σ ∧ 0 ≤ Kt ∧ 0 ≤ K0 ∧ 0 ≤ Kf ∧ 0 ≤ Cn ∧
    ∀ {δb : ℝ},0<δb → ∃ τ1 : ℝ,0<τ1 ∧ ∀ {τ : ℝ},0 ≤ τ → τ ≤ τ1 → ∀ {δ : ℝ},0<δ →
    ∀ (n M : ℕ) [NeZero M] (ε : ℝ) (hε : 0 ≤ ε) (hs : 3*ε<ν^4),ε ≤ e0 → 2*(R+1)<n+1 →
    ∀ {fE fO : ι → ℤ → Face M → ℝ},(∀ i,PtSum A R (fE i) ∧ PtSum A R (fO i) ∧
      (∀ p x,fE i (-p) (-x)=fE i p x) ∧ ∀ p x,fO i (-p) (-x)=-fO i p x) →
    let U := hartreeEnergyRoot n M hν zero_le_one hε hs
    let B := (energyDriftMatrix U)ᵀ
    ∃ Hb : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ,Hbᵀ=Hb ∧ ∀ t ∈ Set.Icc 0 T0,
    let Sw := 1+τ • (symA U ν S c d fE fO t-Cn • Hb+δb • ((B^(2*R+4))ᵀ*B^(2*R+4)))
    (∀ y : SlabCoord (Site n M) → ℝ,wsum (fun _ => 1) y/2 ≤ bil Sw y y ∧ bil Sw y y ≤ 3/2*wsum (fun _ => 1) y) ∧
    ∀ y : SlabCoord (Site n M) → ℝ,
      (n:ℝ)*bil (Bᵀ*Sw+Sw*B) y y-τ*bil (symAt U ν T1 S c d fE fO t) y y ≤
        τ*(bil (symRD ν T1 S c d fE fO t) y y+(n:ℝ)*ε*Kt*wsum (endWeight α) (dmv U y)+
          K0*(1/n+ε+δ+ε^2/δ)*(wsum (fun _ => 1) y+wsum (fun _ => 1) (dmv U y))+
          Kf*(1+1/δ)*wsum (faceWt σ) y)-(n:ℝ)*faceMom U y 0^2 := by
  obtain ⟨α,σ,Kb,Kt,K0,Kf,hα,hσ,hKb,hKt,hK0,hKf,st⟩ := sym_step hν he0 he00 S T0 hc A R
  obtain ⟨KA,hKA0,hKA⟩ := sym_norm hν he00 S T0 hc A R
  obtain ⟨Cp,hCpd⟩ : ∃ x : ℝ,x=(2*(((R+1:ℕ):ℝ)+1))*(16*(2*ν^2+14)^(2*(R+1))*(2*((R+1:ℕ):ℝ)+2)) := ⟨_,rfl⟩
  have hCp : 0 ≤ Cp := by rw [hCpd]; positivity
  refine ⟨α,σ,Kt,K0,Kf,Kb*Cp,hα,hσ,hKt,hK0,hKf,by positivity,?_⟩
  intro δb hδb
  obtain ⟨δ',hδ'd⟩ : ∃ x : ℝ,x=2*δb/(Kb*Cp+1) := ⟨_,rfl⟩
  have hδ' : 0<δ' := by rw [hδ'd]; positivity
  have hCδ : Kb*Cp*δ' ≤ 2*δb := by
    rw [hδ'd,mul_div_assoc',div_le_iff₀ (by positivity)]
    have : 0 ≤ Kb*Cp := by positivity
    nlinarith
  have hCb := FiniteMin.bdC_nonneg (2*R+3) δ' hδ'
  obtain ⟨β0,hβ0d⟩ : ∃ x : ℝ,x=driftCost ν 1 := ⟨_,rfl⟩
  have hβ00 : 0 ≤ β0 := by rw [hβ0d]; exact zero_le_one.trans (drift_cost_one zero_le_one)
  obtain ⟨KS,hKSd⟩ : ∃ x : ℝ,x=KA+Kb*Cp*max (FiniteMin.bdH (2*R+3) δ' β0) 0+δb*(β0^(2*R+4))^2 := ⟨_,rfl⟩
  have hKS : 0 ≤ KS := by rw [hKSd]; have := le_max_right (FiniteMin.bdH (2*R+3) δ' β0) 0; positivity
  refine ⟨min (1/(Kb*Cp*FiniteMin.bdC (2*R+3) δ'+1)) (1/(2*KS+1)),lt_min (by positivity) (by positivity),?_⟩
  intro τ hτ hτ1' δ hδ n M _ ε hε hs heε hR fE fO hf
  have hτ1 := hτ1'.trans (min_le_left _ _)
  have hτ2 := hτ1'.trans (min_le_right _ _)
  dsimp only
  have hn : 0<n := by omega
  have hβ : ‖(energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs))ᵀ‖ ≤ driftCost ν 1 := by
    rw [transpose_norm192]
    exact op192 (zero_le_one.trans (drift_cost_one zero_le_one)) (energy_drift_bound hν zero_le_one hε hs)
  obtain ⟨Hb,hHb,hHn,hbd⟩ := slab_boundary_u hn (hartreeEnergyRoot n M hν zero_le_one hε hs)
    (zero_le_one.trans (drift_cost_one zero_le_one)) hβ (2*R+3) hδ'
  refine ⟨Hb,hHb,fun t ht => ⟨fun y => ?_,fun y => ?_⟩⟩
  · -- `I/2≤S≤3I/2`
    rw [← hβ0d] at hβ hHn
    have hAn := hKA n M ε hε hs heε hR (fun i => ⟨(hf i).1,(hf i).2.1⟩) t ht
    have hP : ‖(((energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs))ᵀ)^(2*R+4))ᵀ*
        ((energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs))ᵀ)^(2*R+4)‖ ≤ (β0^(2*R+4))^2 := by
      have pw : ‖((energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs))ᵀ)^(2*R+4)‖ ≤ β0^(2*R+4) :=
        (norm_pow_le' _ (by omega)).trans (pow_le_pow_left₀ (norm_nonneg _) hβ _)
      refine (l2_opNorm_mul _ _).trans ?_
      rw [transpose_norm192,sq]
      exact mul_le_mul pw pw (norm_nonneg _) (pow_nonneg hβ00 _)
    set Mx := symA (hartreeEnergyRoot n M hν zero_le_one hε hs) ν S c d fE fO t-(Kb*Cp) • Hb+
      δb • ((((energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs))ᵀ)^(2*R+4))ᵀ*
        ((energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs))ᵀ)^(2*R+4)) with hMx
    have hMn : ‖Mx‖ ≤ KS := by
      rw [hMx,hKSd]
      refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add hAn ?_)) ?_)
      · rw [norm_smul,Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left (hHn.trans (le_max_left _ _)) (by positivity)
      · rw [norm_smul,Real.norm_of_nonneg hδb.le]
        exact mul_le_mul_of_nonneg_left hP hδb.le
    have b := opn_bil_J Mx y
    have w1 : bil (1 : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) y y=wsum (fun _ => 1) y := by
      rw [wsum_bil]; congr 1; unfold wdiag
      rw [← diagonal_one]; congr 1; funext a; rcases a with a|a <;> rfl
    have p1 := wsum_nonneg' (fun _ => zero_le_one) y
    have hτK : τ*KS ≤ 1/2 := by
      rw [le_div_iff₀ (by positivity)] at hτ2
      nlinarith
    rw [bil_add,bil_smul,w1]
    have k1 : |τ*bil Mx y y| ≤ τ*KS*wsum (fun _ => 1) y := by
      rw [abs_mul,abs_of_nonneg hτ,mul_assoc]
      exact mul_le_mul_of_nonneg_left (b.trans (mul_le_mul_of_nonneg_right hMn p1)) hτ
    have k2 : τ*KS*wsum (fun _ => 1) y ≤ 1/2*wsum (fun _ => 1) y := mul_le_mul_of_nonneg_right hτK p1
    constructor
    · linarith [neg_abs_le (τ*bil Mx y y)]
    · linarith [le_abs_self (τ*bil Mx y y)]
  have hτC : τ*(Kb*Cp)*FiniteMin.bdC (2*R+3) δ' ≤ 1 := by
    have h1 : τ*(Kb*Cp*FiniteMin.bdC (2*R+3) δ'+1) ≤ 1 := by
      rw [le_div_iff₀ (by positivity)] at hτ1; linarith
    have : 0 ≤ τ := hτ
    nlinarith
  -- the matrix of the right side
  obtain ⟨Sd,hSdd⟩ : ∃ x : ℝ,x=1/(n:ℝ)+ε+δ+ε^2/δ := ⟨_,rfl⟩
  set U := hartreeEnergyRoot n M hν zero_le_one hε hs with hUd
  set Y : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ :=
    symAt U ν T1 S c d fE fO t+symRD ν T1 S c d fE fO t+((n:ℝ)*ε*Kt) • dWE U (endWeight α)+
      (K0*Sd) • (wdiag (fun _ => 1)+dWE U (fun _ => 1))+(Kf*(1+1/δ)) • wdiag (faceWt σ) with hYd
  have hY : ∀ z : SlabCoord (Site n M) → ℝ,bil Y z z=bil (symAt U ν T1 S c d fE fO t) z z+
      (bil (symRD ν T1 S c d fE fO t) z z+(n:ℝ)*ε*Kt*wsum (endWeight α) (dmv U z)+
        K0*Sd*(wsum (fun _ => 1) z+wsum (fun _ => 1) (dmv U z))+Kf*(1+1/δ)*wsum (faceWt σ) z) := by
    intro z
    rw [hYd]
    simp only [bil_add,bil_smul,← wsum_bil,← wsum_dW]
    ring
  have hleg : ∀ z : SlabCoord (Site n M) → ℝ,(n:ℝ)*bil (((energyDriftMatrix U)ᵀ)ᵀ*symA U ν S c d fE fO t+
      symA U ν S c d fE fO t*(energyDriftMatrix U)ᵀ) z z ≤
      bil Y z z+(n:ℝ)*(Kb*Cp)*∑ l ∈ range (2*R+3+1),faceMom U z l^2 := by
    intro z
    have k := st hδ n M ε hε hs heε hR hf t ht z
    try dsimp only at k
    rw [bil_sub,bil_smul] at k
    have bp := band_pay hν hε hs z (R+1)
    rw [← hCpd,show 2*(R+1)+2=2*R+3+1 by ring] at bp
    have hnn : (0:ℝ) ≤ n := Nat.cast_nonneg _
    have b2 := mul_le_mul_of_nonneg_left bp (mul_nonneg hnn hKb)
    rw [hY,← hSdd] at *
    rw [← hSdd] at k
    nlinarith only [k,b2]
  have ba := band_absorb hn (root_symm hν zero_le_one hε hs) (symA U ν S c d fE fO t) Y Hb
    (by positivity) hτ hCδ hτC hleg hbd y
  try dsimp only at ba
  rw [hY] at ba
  rw [← hSdd]
  have : (n:ℝ)*bil (((energyDriftMatrix U)ᵀ)ᵀ*(1+τ • (symA U ν S c d fE fO t-(Kb*Cp) • Hb+
      δb • ((((energyDriftMatrix U)ᵀ)^(2*R+3+1))ᵀ*((energyDriftMatrix U)ᵀ)^(2*R+3+1))))+
      (1+τ • (symA U ν S c d fE fO t-(Kb*Cp) • Hb+δb • ((((energyDriftMatrix U)ᵀ)^(2*R+3+1))ᵀ*
        ((energyDriftMatrix U)ᵀ)^(2*R+3+1))))*(energyDriftMatrix U)ᵀ) y y ≤ _ := ba
  rw [show 2*R+3+1=2*R+4 by ring] at this
  linarith only [this]

end
end SlabHeat3D
