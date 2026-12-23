import SlabHeat3D.M4GrLoc2

/-!
# M4, le:gr-loc, second line: locality of `H'`

growing.tex le:gr-loc: "`H_i'` is uniformly bounded with a negligible tail beyond distance
`C(T+L_n^2)`." By `Hm_pos`, `H'=\tfrac14(BS-SB)W` with `S=JW`, `W=Ω^{-1}`; its entries decay
exponentially in the torus distance because those of each factor do and products of such
matrices do (`prod_decay`). The inverse root is a spectral power (`inv_root_decay`).
-/

namespace SlabHeat3D
open Finset Matrix Tensor EulerSum FiniteMin ProdBasis MeasureTheory Set
open scoped ComplexConjugate Matrix.Norms.L2Operator MatrixOrder
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

section generic
variable {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]

/-- **Products of exponentially local matrices are local.** -/
theorem prod_decay (X : Matrix α β ℝ) (Y : Matrix β γ ℝ) (d1 : α → β → ℝ) (d2 : β → γ → ℝ) (d3 : α → γ → ℝ)
    {P Q S μ : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hμ : 0 ≤ μ)
    (hX : ∀ a b,|X a b| ≤ P*Real.exp (-μ*d1 a b)) (hY : ∀ b c,|Y b c| ≤ Q*Real.exp (-μ*d2 b c))
    (h2 : ∀ b c,0 ≤ d2 b c) (htri : ∀ a b c,d3 a c ≤ d1 a b+d2 b c)
    (hsum : ∀ a,∑ b,Real.exp (-(μ/2)*d1 a b) ≤ S) (a : α) (c : γ) :
    |(X*Y) a c| ≤ P*Q*S*Real.exp (-(μ/2)*d3 a c) := by
  rw [mul_apply]
  have pt : ∀ b,|X a b*Y b c| ≤ P*Q*Real.exp (-(μ/2)*d3 a c)*Real.exp (-(μ/2)*d1 a b) := by
    intro b
    rw [abs_mul]
    refine (mul_le_mul (hX a b) (hY b c) (abs_nonneg _) (by positivity)).trans (le_of_eq_of_le
      (by ring : P*Real.exp (-μ*d1 a b)*(Q*Real.exp (-μ*d2 b c))=P*Q*(Real.exp (-μ*d1 a b)*Real.exp (-μ*d2 b c))) ?_)
    rw [mul_assoc (P*Q)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
    have := htri a b c
    have := h2 b c
    nlinarith
  calc |∑ b,X a b*Y b c| ≤ ∑ b,P*Q*Real.exp (-(μ/2)*d3 a c)*Real.exp (-(μ/2)*d1 a b) :=
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b _ => pt b)
    _ = P*Q*Real.exp (-(μ/2)*d3 a c)*∑ b,Real.exp (-(μ/2)*d1 a b) := by rw [mul_sum]
    _ ≤ P*Q*Real.exp (-(μ/2)*d3 a c)*S := mul_le_mul_of_nonneg_left (hsum a) (by positivity)
    _ = _ := by ring

end generic

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

/-- **Exponential locality of the inverse bare root**, uniformly in `n,M` (spectral power `-1/2`). -/
theorem inv_root_decay {ν : ℝ} (hν : 0<ν) :
    ∃ t>0,∃ L>0,∀ (n M : ℕ) [NeZero M] (i j : Site n M),
      |(bareRoot ν n M)⁻¹ i j| ≤ L*Real.exp (-t*torusSteps i j) := by
  have hu : (0:ℝ)<ν^2 := by positivity
  have hcont : ContinuousOn (fun x : ℝ => (Real.sqrt x)⁻¹) (Icc (ν^2) (ν^2+12)) :=
    Real.continuous_sqrt.continuousOn.inv₀ fun x hx => (Real.sqrt_pos.2 (hu.trans_le hx.1)).ne'
  obtain ⟨q,hq,L,lp,h⟩ := local_cfc_decay hu (by positivity : (0:ℝ) ≤ ν^2+12) (-1/2)
    (fun x => (Real.sqrt x)⁻¹) hcont (fun x hx => by
      show (Real.sqrt x)⁻¹=_
      rw [Real.sqrt_eq_rpow,← Real.rpow_neg hx.le]; norm_num)
  refine ⟨-Real.log q,neg_pos.mpr (Real.log_neg hq.1 hq.2),L,lp,?_⟩
  intro n M _ i j
  have hK := bare_periodic_positive (n:=n) (M:=M) hν
  have r := h (Site n M) torusSteps torusSteps_self torusSteps_tri (barePeriodic ν n M)
    hK.isHermitian.isSelfAdjoint (bare_periodic_support ν) (bare_periodic_spectrum hν) i j
  have e : bareRoot ν n M=cfc Real.sqrt (barePeriodic ν n M) := by
    unfold bareRoot; rw [CFC.sqrt_eq_real_sqrt _ hK.posSemidef.nonneg,cfcₙ_eq_cfc (hf0:=Real.sqrt_zero)]
  have sp := bare_periodic_spectrum (n:=n) (M:=M) hν
  have einv : (bareRoot ν n M)⁻¹=cfc (fun x : ℝ => (Real.sqrt x)⁻¹) (barePeriodic ν n M) := by
    refine Matrix.inv_eq_left_inv ?_
    have hsa : IsSelfAdjoint (barePeriodic ν n M) := hK.isHermitian.isSelfAdjoint
    rw [e,← cfc_mul (fun x : ℝ => (Real.sqrt x)⁻¹) Real.sqrt (barePeriodic ν n M) (hcont.mono sp)
      Real.continuous_sqrt.continuousOn]
    rw [cfc_congr (g:=fun _ => (1:ℝ)) (fun x hx => inv_mul_cancel₀ (Real.sqrt_pos.2 (hu.trans_le (sp hx).1)).ne'),
      cfc_const_one ℝ (barePeriodic ν n M) hsa]
  rw [einv]
  refine r.trans (le_of_eq ?_)
  rw [neg_neg,mul_comm (Real.log q),Real.exp_nat_mul,Real.exp_log hq.1]

/-! ### Torus locality of matrices between sites and coordinates -/

/-- Exponential decay in the torus distance of the sites read by `fa`, `fb`. -/
def TLoc {α β : Type} (fa : α → I) (fb : β → I) (X : Matrix α β ℝ) (Q μ : ℝ) : Prop :=
  ∀ a b,|X a b| ≤ Q*Real.exp (-μ*(torusSteps (fa a) (fb b):ℝ))

theorem sumI_exp (x : I) {s : ℝ} (hs : 0<s) :
    ∑ y : I,Real.exp (-s*(torusSteps x ((id : I → I) y):ℝ)) ≤ 2*(2*(1+1/s))^3 := by
  have := torus_exp_sum x hs
  have : 0 ≤ (2*(1+1/s))^3 := by positivity
  simp only [id]; linarith

theorem sumJ_exp (x : I) {s : ℝ} (hs : 0<s) :
    ∑ c : J,Real.exp (-s*(torusSteps x (coordSite c):ℝ)) ≤ 2*(2*(1+1/s))^3 := by
  rw [Fintype.sum_sum_type]
  have := torus_exp_sum x hs
  simp only [coordSite,Sum.elim_inl,Sum.elim_inr,id]
  linarith

theorem tloc_mul {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] {fa : α → Site n M} {fb : β → Site n M} {fc : γ → Site n M} {X : Matrix α β ℝ} {Y : Matrix β γ ℝ} {P Q μ : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hμ : 0<μ)
    (hX : TLoc fa fb X P μ) (hY : TLoc fb fc Y Q μ)
    (hS : ∀ x,∑ b,Real.exp (-(μ/2)*(torusSteps x (fb b):ℝ)) ≤ 2*(2*(1+1/(μ/2)))^3) :
    TLoc fa fc (X*Y) (P*Q*(2*(2*(1+1/(μ/2)))^3)) (μ/2) := fun a c =>
  prod_decay X Y (fun a b => (torusSteps (fa a) (fb b):ℝ)) (fun b c => (torusSteps (fb b) (fc c):ℝ))
    (fun a c => (torusSteps (fa a) (fc c):ℝ)) hP hQ hμ.le hX hY (fun _ _ => Nat.cast_nonneg _)
    (fun a b c => by
      show (torusSteps (fa a) (fc c):ℝ) ≤ (torusSteps (fa a) (fb b):ℝ)+(torusSteps (fb b) (fc c):ℝ)
      exact_mod_cast torusSteps_tri (fa a) (fb b) (fc c)) (fun a => hS (fa a)) a c

theorem tloc_mono {α β : Type} {fa : α → Site n M} {fb : β → Site n M} {X : Matrix α β ℝ} {Q μ μ' Q' : ℝ} (hX : TLoc fa fb X Q μ) (hQ : 0 ≤ Q') (hQQ : Q ≤ Q')
    (hμ : μ' ≤ μ) : TLoc fa fb X Q' μ' := fun a b => by
  refine (hX a b).trans ?_
  have : 0 ≤ (torusSteps (fa a) (fb b):ℝ) := Nat.cast_nonneg _
  have e : Real.exp (-μ*(torusSteps (fa a) (fb b):ℝ)) ≤ Real.exp (-μ'*(torusSteps (fa a) (fb b):ℝ)) :=
    Real.exp_le_exp.2 (by nlinarith)
  exact mul_le_mul hQQ e (Real.exp_pos _).le hQ

theorem tloc_tr {α β : Type} {fa : α → Site n M} {fb : β → Site n M} {X : Matrix α β ℝ} {Q μ : ℝ} (hX : TLoc fa fb X Q μ) : TLoc fb fa Xᵀ Q μ := fun b a => by
  show |X a b| ≤ Q*Real.exp (-μ*(torusSteps (fb b) (fa a):ℝ))
  rw [torusSteps_symm]; exact hX a b

theorem tloc_add {α β : Type} {fa : α → Site n M} {fb : β → Site n M} {X Y : Matrix α β ℝ} {P Q μ : ℝ} (hX : TLoc fa fb X P μ) (hY : TLoc fa fb Y Q μ) :
    TLoc fa fb (X+Y) (P+Q) μ := fun a b => by
  rw [add_apply]; refine (abs_add_le _ _).trans ?_; have := hX a b; have := hY a b; nlinarith

theorem tloc_sub {α β : Type} {fa : α → Site n M} {fb : β → Site n M} {X Y : Matrix α β ℝ} {P Q μ : ℝ} (hX : TLoc fa fb X P μ) (hY : TLoc fa fb Y Q μ) :
    TLoc fa fb (X-Y) (P+Q) μ := fun a b => by
  rw [sub_apply]; refine (abs_sub _ _).trans ?_; have := hX a b; have := hY a b; nlinarith

theorem tloc_smul {α β : Type} {fa : α → Site n M} {fb : β → Site n M} {X : Matrix α β ℝ} {Q μ : ℝ} (c : ℝ) (hX : TLoc fa fb X Q μ) :
    TLoc fa fb (c • X) (abs c*Q) μ := fun a b => by
  rw [smul_apply,smul_eq_mul,abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hX a b) (abs_nonneg c)

theorem tloc_cube {X : Matrix I I ℝ} {Q μ : ℝ} (hQ : 0 ≤ Q) (hμ : 0 ≤ μ) (hX : TLoc id id X Q μ) :
    TLoc id id (X ⊙ X ⊙ X) (Q^3) μ := fun a b => by
  simp only [hadamard_apply,abs_mul]
  have h := hX a b
  have h0 : 0 ≤ (torusSteps (id a) (id b):ℝ) := Nat.cast_nonneg _
  have e1 : Real.exp (-μ*(torusSteps (id a) (id b):ℝ)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have e0 := Real.exp_pos (-μ*(torusSteps (id a) (id b):ℝ))
  have hx := abs_nonneg (X a b)
  calc abs (X a b)*abs (X a b)*abs (X a b) ≤ (Q*1)*(Q*1)*(Q*Real.exp (-μ*(torusSteps (id a) (id b):ℝ))) := by
        gcongr <;> exact h.trans (mul_le_mul_of_nonneg_left e1 hQ)
    _ = _ := by ring

theorem tloc_int {f : ℝ → Matrix J J ℝ} (hf : Continuous f) {T Q μ : ℝ} (hT : 0 ≤ T)
    (h : ∀ t ∈ Icc (0:ℝ) T,TLoc coordSite coordSite (f t) Q μ) :
    TLoc coordSite coordSite (∫ t in Icc (0:ℝ) T,f t) (Q*T) μ := fun a b => by
  let L : Matrix J J ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℝ a b)
  have e : (∫ t in Icc (0:ℝ) T,f t) a b=∫ t in Icc (0:ℝ) T,f t a b := by
    have := L.integral_comp_comm (hf.integrableOn_Icc (μ:=volume) (a:=0) (b:=T))
    simpa [L] using this.symm
  rw [e]
  have b' := norm_setIntegral_le_of_norm_le_const (μ:=volume) (s:=Icc (0:ℝ) T)
    (C:=Q*Real.exp (-μ*(torusSteps (coordSite a) (coordSite b):ℝ))) (f:=fun t => f t a b)
    measure_Icc_lt_top (fun t ht => by rw [Real.norm_eq_abs]; exact h t ht a b)
  rw [Real.norm_eq_abs,Measure.real,Real.volume_Icc,ENNReal.toReal_ofReal (by linarith)] at b'
  refine b'.trans (le_of_eq ?_)
  ring

/-! ### The kernels and returns -/

/-- The row-sum constant of `tloc_mul`. -/
def sB (μ : ℝ) : ℝ := 2*(2*(1+1/(μ/2)))^3

theorem sB_nonneg {μ : ℝ} (hμ : 0<μ) : 0 ≤ sB μ := by unfold sB; positivity

/-- The reading rows `siteReadingRow A b` (position rows of `A`, or momentum rows) are local. -/
theorem srr_loc {A : Matrix I I ℝ} {L μ : ℝ} (hL : 0 ≤ L) (hA : TLoc id id A L μ) (b : Bool) :
    TLoc id coordSite (siteReadingRow A b : Matrix I J ℝ) (L+1) μ := by
  intro i c
  cases b
  · rw [srr_false]
    rcases c with c|c
    · simp only [rowsF,energyPositionRow,Sum.elim_inl,coordSite]
      refine (hA i c).trans ?_
      gcongr; linarith
    · simp only [rowsF,energyPositionRow,Sum.elim_inr,abs_zero]; positivity
  · rw [srr_true]
    simp only [momT]
    split_ifs with h
    · subst h
      simp only [coordSite,Sum.elim_inr,id,torusSteps_self,CharP.cast_eq_zero,mul_zero,Real.exp_zero,
        mul_one,abs_one]
      linarith
    · simp only [abs_zero]; positivity

theorem sumI' (x : I) {μ : ℝ} (hμ : 0<μ) :
    ∑ y : I,Real.exp (-(μ/2)*(torusSteps x ((id : I → I) y):ℝ)) ≤ 2*(2*(1+1/(μ/2)))^3 :=
  sumI_exp x (by positivity)

theorem sumJ' (x : I) {μ : ℝ} (hμ : 0<μ) :
    ∑ c : J,Real.exp (-(μ/2)*(torusSteps x (coordSite c):ℝ)) ≤ 2*(2*(1+1/(μ/2)))^3 :=
  sumJ_exp x (by positivity)

theorem tloc_nonneg {α β : Type} [Nonempty α] [Nonempty β] {fa : α → Site n M} {fb : β → Site n M}
    {X : Matrix α β ℝ} {Q μ : ℝ} (hX : TLoc fa fb X Q μ) : 0 ≤ Q := by
  obtain ⟨a⟩ := ‹Nonempty α›; obtain ⟨b⟩ := ‹Nonempty β›
  have h := (abs_nonneg _).trans (hX a b)
  exact nonneg_of_mul_nonneg_left h (Real.exp_pos _)

/-- The constant of `kernel_loc`. -/
def kC (L μ : ℝ) : ℝ := (L+1)^2*sB (μ/4)*sB (μ/8)*((L+1)^2*sB μ*sB (μ/2))^3

theorem kC_nonneg {L μ : ℝ} (hL : 0 ≤ L) (hμ : 0<μ) : 0 ≤ kC L μ := by
  unfold kC
  have := sB_nonneg hμ; have := sB_nonneg (show 0<μ/2 by positivity)
  have := sB_nonneg (show 0<μ/4 by positivity); have := sB_nonneg (show 0<μ/8 by positivity)
  have : 0 ≤ (L+1)^2 := by positivity
  apply_rules [mul_nonneg,pow_nonneg]

/-- **Locality of the equal-time kernels** `kernel205 A E b`, cubic in the size of `E`. -/
theorem kernel_loc {A : Matrix I I ℝ} {E : Matrix J J ℝ} {L Q μ : ℝ} (hL : 0 ≤ L) (hQ : 0 ≤ Q) (hμ : 0<μ)
    (hA : TLoc id id A L μ) (hE : TLoc coordSite coordSite E Q μ) (b : Bool) :
    TLoc coordSite coordSite (kernel205 A E b) (kC L μ*Q^3) (μ/16) := by
  have hR := fun b => srr_loc hL hA b
  have h1 := tloc_mul (by positivity) hQ hμ (hR false) hE (sumJ' · hμ)
  have h2 := tloc_mul (tloc_nonneg h1) (by positivity) (by positivity) h1
    (tloc_mono (tloc_tr (hR false)) (by positivity) le_rfl (by linarith)) (sumJ' · (by positivity))
  have hl : line205 A E=rowsF A*E*(rowsF A)ᵀ := by rw [line205_eq]; rfl
  have h2' : TLoc id id (line205 A E) ((L+1)^2*sB μ*sB (μ/2)*Q) (μ/2/2) := by
    rw [hl,← srr_false]
    have e : (L+1)*Q*(2*(2*(1+1/(μ/2)))^3)*(L+1)*(2*(2*(1+1/(μ/2/2)))^3)=(L+1)^2*sB μ*sB (μ/2)*Q := by
      unfold sB; ring
    exact tloc_mono h2 (e ▸ tloc_nonneg h2) (le_of_eq e) le_rfl
  have h3 := tloc_cube (tloc_nonneg h2') (by positivity) h2'
  have h4 := tloc_mul (by positivity) (tloc_nonneg h3)
    (by positivity) (tloc_mono (tloc_tr (hR b)) (by positivity) le_rfl (by linarith)) h3 (sumI' · (by positivity))
  have h5 := tloc_mul (tloc_nonneg h4) (by positivity) (by positivity) h4
    (tloc_mono (hR true) (by positivity) le_rfl (by linarith)) (sumI' · (by positivity))
  unfold kernel205
  refine tloc_mono h5 (mul_nonneg (kC_nonneg hL hμ) (by positivity)) (le_of_eq ?_) (by linarith)
  have e1 : μ/2/2/2=μ/8 := by ring
  have e2 : μ/2/2=μ/4 := by ring
  simp only [e1,e2]
  unfold kC sB; ring

/-- **Locality of the torus cut** `B=6K_q-6∫_0^T K(t)P(t)^T`, with size `C(1+T)e^{4Tκ}`. -/
theorem cut_loc {ν : ℝ} (hν : 0<ν) :
    ∃ C κ μ : ℝ,0 ≤ C ∧ 0 ≤ κ ∧ 0<μ ∧ ∀ (n M : ℕ) [NeZero M] {T : ℝ},0 ≤ T →
      TLoc coordSite coordSite (periodicCut205 (n:=n) (M:=M) ν T) (C*(1+T)*Real.exp (4*T*κ)) μ := by
  obtain ⟨tV,htV,LV,hLV,hV⟩ := inv_root_decay hν
  obtain ⟨κ,μp,hκ,hμp,hP⟩ := per_locality hν
  set μ0 := min tV μp
  have hμ0 : 0<μ0 := lt_min htV hμp
  have hk := kC_nonneg hLV.le hμ0
  have hs := sB_nonneg (show 0<μ0/16 by positivity)
  refine ⟨6*kC LV μ0*(1+sB (μ0/16)),κ,μ0/32,by positivity,hκ,by positivity,?_⟩
  intro n M _ T hT
  have hA : TLoc id id (bareRoot ν n M)⁻¹ LV μ0 :=
    tloc_mono (fun i j => hV n M i j) hLV.le le_rfl (min_le_left _ _)
  have hPt : ∀ t,TLoc coordSite coordSite (perMat ν n M t) (Real.exp (abs t*κ)) μ0 := fun t =>
    tloc_mono (fun b c => by simpa [torusDist] using hP n M t b c) (Real.exp_pos _).le le_rfl (min_le_right _ _)
  -- the equal-time kernel
  have hK : TLoc coordSite coordSite (periodicKernel205 (n:=n) (M:=M) ν 0 false) (kC LV μ0) (μ0/16) := by
    have h := kernel_loc hLV.le (Real.exp_pos _).le hμ0 hA (hPt 0) false
    unfold periodicKernel205; rw [rot_transpose hν]
    simpa using h
  -- the returns
  have hR : ∀ t ∈ Icc (0:ℝ) T,TLoc coordSite coordSite (periodicReturn205 (n:=n) (M:=M) ν t)
      (kC LV μ0*sB (μ0/16)*Real.exp (4*T*κ)) (μ0/32) := by
    intro t ht
    have hQ : Real.exp (abs t*κ) ≤ Real.exp (T*κ) := by
      rw [abs_of_nonneg ht.1]; exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ht.2 hκ)
    have h1 := kernel_loc hLV.le (Real.exp_pos _).le hμ0 hA (hPt t) true
    have h2 := tloc_mul (tloc_nonneg h1) (Real.exp_pos _).le (by positivity) h1
      (tloc_mono (tloc_tr (hPt t)) (Real.exp_pos _).le le_rfl (by linarith)) (sumJ' · (by positivity))
    rw [ret_per_eq hν,retM,← kernel205_true]
    have e : μ0/16/2=μ0/32 := by ring
    rw [e] at h2
    refine tloc_mono h2 (by positivity) ?_ le_rfl
    have e4 : Real.exp (4*T*κ)=Real.exp (T*κ)^4 := by rw [← Real.exp_nat_mul]; ring_nf
    rw [e4]
    have h0 := (Real.exp_pos (abs t*κ)).le
    calc kC LV μ0*Real.exp (abs t*κ)^3*Real.exp (abs t*κ)*(2*(2*(1+1/(μ0/32)))^3)
        = kC LV μ0*sB (μ0/16)*Real.exp (abs t*κ)^4 := by unfold sB; ring
      _ ≤ kC LV μ0*sB (μ0/16)*Real.exp (T*κ)^4 := by gcongr
  have hI := tloc_int (periodic_cont205 hν) hT hR
  have hc := tloc_sub (tloc_smul 6 (tloc_mono hK hk le_rfl (by linarith))) (tloc_smul 6 hI)
  unfold periodicCut205
  refine tloc_mono hc (by positivity) ?_ le_rfl
  have e1 : 1 ≤ Real.exp (4*T*κ) := Real.one_le_exp (by positivity)
  rw [abs_of_pos (by norm_num : (0:ℝ)<6)]
  nlinarith [mul_nonneg hk hs,mul_nonneg (mul_nonneg hk hs) hT,mul_nonneg hk hT]

theorem W_loc {A : Matrix I I ℝ} {L μ : ℝ} (hL : 0 ≤ L) (hA : TLoc id id A L μ) :
    TLoc coordSite coordSite (Matrix.fromBlocks A 0 0 A : Matrix J J ℝ) L μ := by
  intro b c
  rcases b with b|b <;> rcases c with c|c <;>
    simp only [fromBlocks_apply₁₁,fromBlocks_apply₁₂,fromBlocks_apply₂₁,fromBlocks_apply₂₂,zero_apply,
      abs_zero,coordSite,Sum.elim_inl,Sum.elim_inr] <;> first | exact hA b c | positivity

theorem J_loc {A : Matrix I I ℝ} {L μ : ℝ} (hL : 0 ≤ L) (hA : TLoc id id A L μ) :
    TLoc coordSite coordSite ((freeDrift A)ᵀ : Matrix J J ℝ) L μ := by
  intro b c
  have hA' : ∀ i k,|A k i| ≤ L*Real.exp (-μ*(torusSteps i k:ℝ)) := fun i k => by
    rw [torusSteps_symm]; exact hA k i
  rcases b with b|b <;> rcases c with c|c <;>
    simp only [freeDrift,transpose_apply,fromBlocks_apply₁₁,fromBlocks_apply₁₂,fromBlocks_apply₂₁,
      fromBlocks_apply₂₂,zero_apply,neg_apply,abs_neg,abs_zero,one_apply,coordSite,Sum.elim_inl,Sum.elim_inr,id] <;>
    first | positivity | exact hA' b c

/-- **`H'` is exponentially local on the torus**, with size `C(1+T)e^{4Tκ}` (growing.tex le:gr-loc:
"`H_i'` is uniformly bounded with a negligible tail beyond distance `C(T+L_n^2)`"). -/
theorem Hm_loc {ν : ℝ} (hν : 0<ν) :
    ∃ C κ μ : ℝ,0 ≤ C ∧ 0 ≤ κ ∧ 0<μ ∧ ∀ (n M : ℕ) [NeZero M] {T : ℝ},0 ≤ T →
      TLoc coordSite coordSite (Hm (n:=n) (M:=M) ν T) (C*(1+T)*Real.exp (4*T*κ)) μ := by
  obtain ⟨CB,κ,μB,hCB,hκ,hμB,hB⟩ := cut_loc hν
  obtain ⟨tV,htV,LV,hLV,hV⟩ := inv_root_decay hν
  obtain ⟨rV,hrV,LR,hLR,hR⟩ := bare_root_decay hν
  set μ1 := min μB (min rV tV)
  have hμ1 : 0<μ1 := lt_min hμB (lt_min hrV htV)
  have s0 := sB_nonneg hμ1; have s1 := sB_nonneg (show 0<μ1/2 by positivity)
  have s2 := sB_nonneg (show 0<μ1/4 by positivity)
  set K := 2*(LR*LV*sB μ1*sB (μ1/2))*LV*sB (μ1/4)/4
  have hK : 0 ≤ K := by positivity
  refine ⟨CB*K,κ,μ1/8,by positivity,hκ,by positivity,?_⟩
  intro n M _ T hT
  have hC : 0 ≤ CB*(1+T)*Real.exp (4*T*κ) := by positivity
  have hW : TLoc coordSite coordSite (Wm (n:=n) (M:=M) ν) LV μ1 :=
    W_loc hLV.le (tloc_mono (fun i j => hV n M i j) hLV.le le_rfl ((min_le_right _ _).trans (min_le_right _ _)))
  have hJ : TLoc coordSite coordSite (perGen ν n M) LR μ1 :=
    J_loc hLR.le (tloc_mono (fun i j => hR n M i j) hLR.le le_rfl ((min_le_right _ _).trans (min_le_left _ _)))
  have hBm : TLoc coordSite coordSite (periodicCut205 (n:=n) (M:=M) ν T) (CB*(1+T)*Real.exp (4*T*κ)) μ1 :=
    tloc_mono (hB n M hT) hC le_rfl (min_le_left _ _)
  have hS := tloc_mul hLR.le hLV.le hμ1 hJ hW (sumJ' · hμ1)
  have hS' : TLoc coordSite coordSite (perGen ν n M*Wm ν) (LR*LV*sB μ1) (μ1/2) := hS
  have h1 := tloc_mul hC (by positivity) (by positivity) (tloc_mono hBm hC le_rfl (by linarith)) hS'
    (sumJ' · (by positivity))
  have h2 := tloc_mul (by positivity) hC (by positivity) hS' (tloc_mono hBm hC le_rfl (by linarith))
    (sumJ' · (by positivity))
  have h3 := tloc_sub h1 h2
  have h4 := tloc_mul (by positivity) hLV.le (by positivity) h3
    (tloc_mono hW hLV.le le_rfl (by linarith)) (sumJ' · (by positivity))
  have h5 := tloc_smul (1/4) h4
  rw [Hm_pos hν T]
  have e : μ1/2/2/2=μ1/8 := by ring
  rw [e] at h5
  refine tloc_mono h5 (by positivity) (le_of_eq ?_) le_rfl
  have e2 : μ1/2/2=μ1/4 := by ring
  rw [abs_of_pos (by norm_num : (0:ℝ)<1/4)]
  simp only [K,sB,e2]; ring

/-! ### A face operator after `H'` -/

/-- `far_entry` with any torus-local matrix in place of the propagation. -/
theorem far_entryP {σ L μ Qp : ℝ} (hσ : 0<σ) (hL : 0 ≤ L) (hμ : 0<μ) (hQp : 0 ≤ Qp) {P : Matrix J J ℝ}
    (hP : TLoc coordSite coordSite P Qp μ)
    {X : Matrix I I ℝ} (hX : ∀ x y,|X x y| ≤ L*Real.exp (-σ*faceDist x y)) (R : ℕ) (b c : J) :
    |((faceGamma (n:=n) (M:=M)-rootPert X)*P*farP R : Matrix J J ℝ) b c| ≤
      ((L+2)*(2*(4*(1+1/(min (σ/4) (μ/2)))*(2*(1+1/(min (σ/4) (μ/2))))^2))*Qp*
        Real.exp (-(min (σ/4) (μ/2))*R))*Real.exp (-(min (σ/4) (μ/2))*faceDist (jSite b) (jSite c)) := by
  set τ := min (σ/4) (μ/2)
  have hτ : 0<τ := lt_min (by positivity) (by positivity)
  have h1 : 4*τ ≤ σ := by have := min_le_left (σ/4) (μ/2); linarith
  have h2 : 2*τ ≤ μ := by have := min_le_right (σ/4) (μ/2); linarith
  set Nt := 4*(1+1/τ)*(2*(1+1/τ))^2
  have hNt : 0 ≤ Nt := by positivity
  rw [farP,mul_diagonal]
  by_cases hf : R<faceDepth (jSite c)
  swap
  · rw [if_neg hf,mul_zero,abs_zero]; positivity
  rw [if_pos hf,mul_one,mul_apply]
  set fb := faceDepth (jSite b); set fc := faceDepth (jSite c)
  have pt : ∀ w,|(faceGamma (n:=n) (M:=M)-rootPert X) b w*P w c| ≤
      (L+2)*Qp*Real.exp (-τ*R)*Real.exp (-τ*faceDist (jSite b) (jSite c))*
        Real.exp (-τ*faceDist (jSite b) (jSite w)) := by
    intro w
    rw [abs_mul]
    have d := delta_entry hσ.le hX b w
    have p : |P w c| ≤ Qp*Real.exp (-(μ*torusDist w c)) := by
      simpa [torusDist,neg_mul,coordSite] using hP w c
    have e1 : Real.exp (-σ*faceDist (jSite b) (jSite w))*Real.exp (-(μ*torusDist w c)) ≤
        Real.exp (-τ*R)*Real.exp (-τ*faceDist (jSite b) (jSite c))*Real.exp (-τ*faceDist (jSite b) (jSite w)) := by
      rw [← Real.exp_add,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
      have hT : torusDist w c=((zN ((jSite c).1-(jSite w).1)).valMinAbs.natAbs:ℕ)+trd (jSite w) (jSite c) :=
        torusSteps_eq _ _
      rw [hT]
      have lip := vm_depth_lip (jSite w).1 (jSite c).1
      have tri := trd_tri (jSite b) (jSite w) (jSite c)
      unfold faceDist
      push_cast
      have := far_exponent (σ:=σ) (μ:=μ) (τ:=τ) (R:=R) hτ.le h1 h2 (fb:=fb) (fw:=faceDepth (jSite w)) (fc:=fc)
        (tbw:=trd (jSite b) (jSite w)) (twc:=trd (jSite w) (jSite c)) (tbc:=trd (jSite b) (jSite c))
        (N:=((zN ((jSite c).1-(jSite w).1)).valMinAbs.natAbs:ℕ)) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by exact_mod_cast tri) (by exact_mod_cast hf) (Nat.cast_nonneg _)
        (by
          have l2 : faceDepth (jSite c) ≤ faceDepth (jSite w)+(zN ((jSite c).1-(jSite w).1)).valMinAbs.natAbs := lip
          have l3 : (faceDepth (jSite c):ℝ) ≤ faceDepth (jSite w)+((zN ((jSite c).1-(jSite w).1)).valMinAbs.natAbs:ℕ) := by
            exact_mod_cast l2
          linarith)
      linarith
    calc abs ((faceGamma (n:=n) (M:=M)-rootPert X) b w)*abs (P w c)
        ≤ ((L+2)*Real.exp (-σ*faceDist (jSite b) (jSite w)))*(Qp*Real.exp (-(μ*torusDist w c))) :=
          mul_le_mul d p (abs_nonneg _) (by positivity)
      _ = (L+2)*Qp*(Real.exp (-σ*faceDist (jSite b) (jSite w))*Real.exp (-(μ*torusDist w c))) := by ring
      _ ≤ _ := by
          have := mul_le_mul_of_nonneg_left e1 (show 0 ≤ (L+2)*Qp by positivity)
          linarith
  have sw : ∑ w : J,Real.exp (-τ*faceDist (jSite b) (jSite w)) ≤ 2*Nt := by
    rw [Fintype.sum_sum_type]
    simp only [jSite,Sum.elim_inl,Sum.elim_inr,id]
    have := face_sum (n:=n) (M:=M) hτ (Sum.elim id id b)
    linarith
  calc |∑ w,(faceGamma (n:=n) (M:=M)-rootPert X) b w*P w c|
      ≤ ∑ w,(L+2)*Qp*Real.exp (-τ*R)*Real.exp (-τ*faceDist (jSite b) (jSite c))*
          Real.exp (-τ*faceDist (jSite b) (jSite w)) := (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun w _ => pt w)
    _ = (L+2)*Qp*Real.exp (-τ*R)*Real.exp (-τ*faceDist (jSite b) (jSite c))*
          ∑ w : J,Real.exp (-τ*faceDist (jSite b) (jSite w)) := by rw [mul_sum]
    _ ≤ (L+2)*Qp*Real.exp (-τ*R)*Real.exp (-τ*faceDist (jSite b) (jSite c))*(2*Nt) :=
        mul_le_mul_of_nonneg_left sw (by positivity)
    _ = _ := by ring

/-- `far_entryP` for any face-local `F`. -/
theorem far_entryF {σ L μ Qp : ℝ} (hσ : 0<σ) (hL : 0 ≤ L) (hμ : 0<μ) (hQp : 0 ≤ Qp) {P : Matrix J J ℝ}
    (hP : TLoc coordSite coordSite P Qp μ)
    {F : Matrix J J ℝ} (hF : ∀ b w,|F b w| ≤ L*Real.exp (-σ*faceDist (jSite b) (jSite w))) (R : ℕ) (b c : J) :
    |(F*P*farP R : Matrix J J ℝ) b c| ≤
      (L*(2*(4*(1+1/(min (σ/4) (μ/2)))*(2*(1+1/(min (σ/4) (μ/2))))^2))*Qp*
        Real.exp (-(min (σ/4) (μ/2))*R))*Real.exp (-(min (σ/4) (μ/2))*faceDist (jSite b) (jSite c)) := by
  set τ := min (σ/4) (μ/2)
  have hτ : 0<τ := lt_min (by positivity) (by positivity)
  have h1 : 4*τ ≤ σ := by have := min_le_left (σ/4) (μ/2); linarith
  have h2 : 2*τ ≤ μ := by have := min_le_right (σ/4) (μ/2); linarith
  set Nt := 4*(1+1/τ)*(2*(1+1/τ))^2
  have hNt : 0 ≤ Nt := by positivity
  rw [farP,mul_diagonal]
  by_cases hf : R<faceDepth (jSite c)
  swap
  · rw [if_neg hf,mul_zero,abs_zero]; positivity
  rw [if_pos hf,mul_one,mul_apply]
  set fb := faceDepth (jSite b); set fc := faceDepth (jSite c)
  have pt : ∀ w,|F b w*P w c| ≤
      L*Qp*Real.exp (-τ*R)*Real.exp (-τ*faceDist (jSite b) (jSite c))*
        Real.exp (-τ*faceDist (jSite b) (jSite w)) := by
    intro w
    rw [abs_mul]
    have d := hF b w
    have p : |P w c| ≤ Qp*Real.exp (-(μ*torusDist w c)) := by
      simpa [torusDist,neg_mul,coordSite] using hP w c
    have e1 : Real.exp (-σ*faceDist (jSite b) (jSite w))*Real.exp (-(μ*torusDist w c)) ≤
        Real.exp (-τ*R)*Real.exp (-τ*faceDist (jSite b) (jSite c))*Real.exp (-τ*faceDist (jSite b) (jSite w)) := by
      rw [← Real.exp_add,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
      have hT : torusDist w c=((zN ((jSite c).1-(jSite w).1)).valMinAbs.natAbs:ℕ)+trd (jSite w) (jSite c) :=
        torusSteps_eq _ _
      rw [hT]
      have lip := vm_depth_lip (jSite w).1 (jSite c).1
      have tri := trd_tri (jSite b) (jSite w) (jSite c)
      unfold faceDist
      push_cast
      have := far_exponent (σ:=σ) (μ:=μ) (τ:=τ) (R:=R) hτ.le h1 h2 (fb:=fb) (fw:=faceDepth (jSite w)) (fc:=fc)
        (tbw:=trd (jSite b) (jSite w)) (twc:=trd (jSite w) (jSite c)) (tbc:=trd (jSite b) (jSite c))
        (N:=((zN ((jSite c).1-(jSite w).1)).valMinAbs.natAbs:ℕ)) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by exact_mod_cast tri) (by exact_mod_cast hf) (Nat.cast_nonneg _)
        (by
          have l2 : faceDepth (jSite c) ≤ faceDepth (jSite w)+(zN ((jSite c).1-(jSite w).1)).valMinAbs.natAbs := lip
          have l3 : (faceDepth (jSite c):ℝ) ≤ faceDepth (jSite w)+((zN ((jSite c).1-(jSite w).1)).valMinAbs.natAbs:ℕ) := by
            exact_mod_cast l2
          linarith)
      linarith
    calc abs (F b w)*abs (P w c)
        ≤ (L*Real.exp (-σ*faceDist (jSite b) (jSite w)))*(Qp*Real.exp (-(μ*torusDist w c))) :=
          mul_le_mul d p (abs_nonneg _) (by positivity)
      _ = L*Qp*(Real.exp (-σ*faceDist (jSite b) (jSite w))*Real.exp (-(μ*torusDist w c))) := by ring
      _ ≤ _ := by
          have := mul_le_mul_of_nonneg_left e1 (show 0 ≤ L*Qp by positivity)
          linarith
  have sw : ∑ w : J,Real.exp (-τ*faceDist (jSite b) (jSite w)) ≤ 2*Nt := by
    rw [Fintype.sum_sum_type]
    simp only [jSite,Sum.elim_inl,Sum.elim_inr,id]
    have := face_sum (n:=n) (M:=M) hτ (Sum.elim id id b)
    linarith
  calc |∑ w,F b w*P w c|
      ≤ ∑ w,L*Qp*Real.exp (-τ*R)*Real.exp (-τ*faceDist (jSite b) (jSite c))*
          Real.exp (-τ*faceDist (jSite b) (jSite w)) := (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun w _ => pt w)
    _ = L*Qp*Real.exp (-τ*R)*Real.exp (-τ*faceDist (jSite b) (jSite c))*
          ∑ w : J,Real.exp (-τ*faceDist (jSite b) (jSite w)) := by rw [mul_sum]
    _ ≤ L*Qp*Real.exp (-τ*R)*Real.exp (-τ*faceDist (jSite b) (jSite c))*(2*Nt) :=
        mul_le_mul_of_nonneg_left sw (by positivity)
    _ = _ := by ring

theorem leg_of_en (A : Matrix J J ℝ) {c : ℝ} (hc : 0 ≤ c) (h : ∀ v,en (A *ᵥ v) ≤ c*en v) {j : ℕ} (i : Fin j)
    (Z : Ten J j) : ‖legOp A i Z‖ ≤ c*‖Z‖ := by
  refine norm_legOp_le A i hc (fun v => ?_) Z
  have h2 := pow_le_pow_left₀ (norm_nonneg _) (h v) 2
  rw [mul_pow,en_sq,en_sq] at h2
  simpa [dotProduct,mulVec,sq] using h2

/-- **A face operator after a torus-local `P`, on one leg**: far columns by the locality of `P`
(`far_entryP`), near columns by the layer masses (growing.tex le:gr-loc, "at the cost above",
i.e. as the cut bonds in le:gr-shift). -/
theorem faceP_leg {ν : ℝ} (hν : 0<ν) {μ : ℝ} (hμ : 0<μ) :
    ∃ τ cE cF : ℝ,0<τ ∧ 0 ≤ cE ∧ 0 ≤ cF ∧ ∀ (n M : ℕ) [NeZero M] {P : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ}
      {Qp G m : ℝ},0 ≤ Qp → 0 ≤ G → TLoc coordSite coordSite P Qp μ →
      ∀ (R : ℕ) {j : ℕ} (i : Fin j) (Z : Ten (SlabCoord (Site n M)) j),
      (∀ Y : Ten (SlabCoord (Site n M)) j,‖legOp P i Y‖ ≤ G*‖Y‖) →
      (∀ l,‖legOp (layerP (n:=n) (M:=M) l) i Z‖ ≤ m) →
      ‖legOp ((faceGamma (n:=n) (M:=M)-rootPert (freeRoot n M hν-bareRoot ν n M))*P) i Z‖ ≤
        cE*Qp*Real.exp (-τ*R)*‖Z‖+(2*R+2)*(cF*(G*m)) := by
  obtain ⟨σ,hσ,L,hL,hX⟩ := face_root_exp hν
  set τ := min (σ/4) (μ/2)
  have hτ : 0<τ := lt_min (by positivity) (by positivity)
  set Nt := 4*(1+1/τ)*(2*(1+1/τ))^2
  have hNt : 0 ≤ Nt := by positivity
  set Ns := 4*(1+1/σ)*(2*(1+1/σ))^2
  have hNs : 0 ≤ Ns := by positivity
  refine ⟨τ,2*((L+2)*(2*Nt))*Nt,2*(L+2)*Ns,hτ,by positivity,by positivity,?_⟩
  intro n M _ P Qp G m hQ hG hP R j i Z hHn hm
  have hm0 : 0 ≤ m := (norm_nonneg _).trans (hm 0)
  set F := faceGamma (n:=n) (M:=M)-rootPert (freeRoot n M hν-bareRoot ν n M)
  have e : F*P=F*P*farP R+∑ l ∈ nearSet R,F*P*layerP l := by
    rw [← mul_sum,← mul_add,far_near_sum,mul_one]
  rw [e,legOp_add,ContinuousLinearMap.add_apply,legOp_sum,ContinuousLinearMap.sum_apply]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · have hent := far_entryP hσ hL.le hμ hQ hP (hX n M) R
    refine (leg_of_en _ (by positivity) (fun v => face_schur hτ (by positivity) _ hent v) i Z).trans (le_of_eq ?_)
    ring
  · have hFn : ∀ W : Ten (SlabCoord (Site n M)) j,‖legOp F i W‖ ≤ 2*(L+2)*Ns*‖W‖ := fun W =>
      leg_of_en F (by positivity) (fun v => face_schur hσ (by positivity) F (delta_entry hσ.le (hX n M)) v) i W
    refine (norm_sum_le _ _).trans ?_
    have hl : ∀ l,‖legOp (F*P*layerP l) i Z‖ ≤ 2*(L+2)*Ns*(G*m) := by
      intro l
      rw [← legOp_mul,← legOp_mul,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply]
      refine (hFn _).trans (mul_le_mul_of_nonneg_left ((hHn _).trans ?_) (by positivity))
      exact mul_le_mul_of_nonneg_left (hm l) hG
    refine (sum_le_sum fun l _ => hl l).trans ?_
    rw [sum_const,nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact_mod_cast nearSet_card R

theorem one_tloc {μ : ℝ} (hμ : 0 ≤ μ) : TLoc coordSite coordSite (1 : Matrix J J ℝ) 1 μ := by
  intro b c
  rw [one_apply]
  split_ifs with h
  · subst h; simp [torusSteps_self]
  · simp only [abs_zero]; positivity

/-! ### The drift difference after `H'` -/

/-- `𝖣_j H_i=H_i𝖣_j-H_iD_i+D_iH_i`: the legs other than `i` commute with `H_i`. -/
theorem cSum_conj (D H : Matrix J J ℝ) {j : ℕ} (i : Fin j) (Z : Ten J j) :
    cSum D (legOp H i Z)=legOp H i (cSum D Z)-legOp H i (legOp D i Z)+legOp D i (legOp H i Z) := by
  simp only [cSum,ContinuousLinearMap.sum_apply]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),← Finset.add_sum_erase _ _ (Finset.mem_univ i),map_add]
  have h : ∀ l ∈ univ.erase i,legOp D l (legOp H i Z)=legOp H i (legOp D l Z) := by
    intro l hl
    have := congrArg (fun F => F Z) (legOp_comm H D (Ne.symm (Finset.ne_of_mem_erase hl)))
    simp only [ContinuousLinearMap.comp_apply] at this
    exact this.symm
  rw [sum_congr rfl h,map_sum]
  abel

/-- One leg of `J-C^T=(Γ-D(U_0-√K_per))-D(U-U_0)` on `P_iZ`. -/
theorem D_leg {ν : ℝ} (hν : 0<ν) {μ : ℝ} (hμ : 0<μ) :
    ∃ τ cE cF : ℝ,0<τ ∧ 0 ≤ cE ∧ 0 ≤ cF ∧ ∀ (n M : ℕ) [NeZero M] {ε : ℝ} (hε : 0≤ε) (hs : 3*ε<ν^4)
      {P : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ} {Qp G m : ℝ},0 ≤ Qp → 0 ≤ G →
      TLoc coordSite coordSite P Qp μ → ∀ (R : ℕ) {j : ℕ} (i : Fin j) (Z : Ten (SlabCoord (Site n M)) j),
      (∀ Y : Ten (SlabCoord (Site n M)) j,‖legOp P i Y‖ ≤ G*‖Y‖) →
      (∀ l,‖legOp (layerP (n:=n) (M:=M) l) i Z‖ ≤ m) →
      ‖legOp (perGen ν n M-(energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs))ᵀ) i (legOp P i Z)‖ ≤
        cE*Qp*Real.exp (-τ*R)*‖Z‖+(2*R+2)*(cF*(G*m))+rootShiftC ν ε*(G*‖Z‖) := by
  obtain ⟨τ,cE,cF,hτ,hcE,hcF,h⟩ := faceP_leg hν hμ
  refine ⟨τ,cE,cF,hτ,hcE,hcF,?_⟩
  intro n M _ ε hε hs P Qp G m hQ hG hP R j i Z hPn hm
  set U := hartreeEnergyRoot n M hν zero_le_one hε hs
  have hu := hroot_symm (n:=n) (M:=M) hν zero_le_one hε hs
  have hp := bare_root_symm (n:=n) (M:=M) hν
  have eD : perGen ν n M-(energyDriftMatrix U)ᵀ=
      (faceGamma (n:=n) (M:=M)-rootPert (freeRoot n M hν-bareRoot ν n M))-rootPert (U-freeRoot n M hν) := by
    rw [driftT_split hu hp,perGen,show U-bareRoot ν n M=(U-freeRoot n M hν)+(freeRoot n M hν-bareRoot ν n M) by abel,
      rootPert_add]
    abel
  rw [eD,legOp_sub',ContinuousLinearMap.sub_apply,← ContinuousLinearMap.comp_apply,legOp_mul]
  have hc : 0 ≤ rootShiftC ν ε := by unfold rootShiftC; positivity
  refine (norm_sub_le _ _).trans (add_le_add (h n M hQ hG hP R i Z hPn hm) ?_)
  refine (rootPert_leg hc (root_shift_op hν hε hs) i _).trans ?_
  exact mul_le_mul_of_nonneg_left (hPn Z) hc

theorem cSum_sub (A B : Matrix J J ℝ) {j : ℕ} (Y : Ten J j) : cSum A Y-cSum B Y=cSum (A-B) Y := by
  simp only [cSum,ContinuousLinearMap.sum_apply,← sum_sub_distrib,legOp_sub',ContinuousLinearMap.sub_apply]

/-- **`(𝖩_j-𝖢_j)P_iZ`** in terms of `(𝖩_j-𝖢_j)Z`, the locality of `P` and the layer masses of `Z`. -/
theorem drift_P {ν : ℝ} (hν : 0<ν) {μ : ℝ} (hμ : 0<μ) :
    ∃ τ cE cF : ℝ,0<τ ∧ 0 ≤ cE ∧ 0 ≤ cF ∧ ∀ (n M : ℕ) [NeZero M] {ε : ℝ} (hε : 0≤ε) (hs : 3*ε<ν^4)
      {P : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ} {Qp G m : ℝ},0 ≤ Qp → 0 ≤ G →
      TLoc coordSite coordSite P Qp μ → ∀ (R : ℕ) {j : ℕ} (i : Fin j) (Z : Ten (SlabCoord (Site n M)) j),
      (∀ Y : Ten (SlabCoord (Site n M)) j,‖legOp P i Y‖ ≤ G*‖Y‖) →
      (∀ l,‖legOp (layerP (n:=n) (M:=M) l) i Z‖ ≤ m) →
      ‖cSum (perGen ν n M) (legOp P i Z)-cSum (energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs))ᵀ
          (legOp P i Z)‖ ≤
        G*‖cSum (perGen ν n M) Z-cSum (energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs))ᵀ Z‖+
        G*(cE*Real.exp (-τ*R)*‖Z‖+(2*R+2)*(cF*m)+rootShiftC ν ε*‖Z‖)+
        (cE*Qp*Real.exp (-τ*R)*‖Z‖+(2*R+2)*(cF*(G*m))+rootShiftC ν ε*(G*‖Z‖)) := by
  obtain ⟨τ,cE,cF,hτ,hcE,hcF,h⟩ := D_leg hν hμ
  refine ⟨τ,cE,cF,hτ,hcE,hcF,?_⟩
  intro n M _ ε hε hs P Qp G m hQ hG hP R j i Z hPn hm
  set D := perGen ν n M-(energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs))ᵀ
  rw [cSum_sub,cSum_sub,cSum_conj D P i Z]
  have h1 : ‖legOp P i (cSum D Z)‖ ≤ G*‖cSum D Z‖ := hPn _
  have h2 : ‖legOp P i (legOp D i Z)‖ ≤ G*(cE*Real.exp (-τ*R)*‖Z‖+(2*R+2)*(cF*m)+rootShiftC ν ε*‖Z‖) := by
    refine (hPn _).trans (mul_le_mul_of_nonneg_left ?_ hG)
    have := h n M hε hs (P:=1) zero_le_one zero_le_one (one_tloc hμ.le) R i Z
      (fun Y => by rw [legOp_one]; simp) hm
    rw [legOp_one] at this
    simpa using this
  have h3 := h n M hε hs hQ hG hP R i Z hPn hm
  refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add h1 h2)) h3)

end

end SlabHeat3D
