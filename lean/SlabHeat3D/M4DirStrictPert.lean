import SlabHeat3D.M4DirKernel

/-!
# M4: le:dir-strict, the margin survives a small perturbation of `g`

directional.tex, proof of le:dir-strict: "Approximate `g` with its first derivatives in `x` and `t`
to a fixed small accuracy by a symbol … the corners of `f` are kept. By the mass bound for `𝒥` more
than half of the strict margins survive. Choose `h_b` and then `δ_b` so that the added symbol in
eq:dir-S keeps the margin; by the second-order Taylor bound for `𝒥`, a fixed small `τ` gives the
claim with `ξ_0` a small multiple of `τ`."

Here the weight is `a=1+τ(f-g+e+w)`: `e` is the error of the symbol approximation of `-g` (and of
`f·1`), small with its first derivatives, and `w` a small time- and position-independent weight
(`δ_bΩ^{2h_b}`). The thresholds `ε_0` for `e,w` and `τ_0` for `τ` depend only on the fixed data.
-/

namespace SlabHeat3D
open Real Set
open scoped ContDiff

noncomputable section

/-- The access profile `g` of le:dir-strict at velocity `v`, with `H` the smooth transition. -/
def accG (D : ℝ) (ψ : ℝ → ℝ) (v t x : ℝ) : ℝ := gProf D v (ψ v) (ψ (-v)) Real.smoothTransition t x

set_option maxHeartbeats 2000000 in
/-- **le:dir-strict, with the perturbation.** The weight `1+τ(f-g+e+w)` satisfies the strict
inequality for all `e,w` small with the derivatives of `e`, and all `τ≤τ_0`, with `ξ_0=κτ`. -/
theorem dir_strict_perturb {K : Type*} [MeasurableSpace K] (v lam : K → ℝ) (hv : Measurable v)
    {lp bm bp vs Ψ V : ℝ} (hbm : 0<bm) (hbmp : bm ≤ bp)
    (hvs : 0<vs) (hV : ∀ k,|v k| ≤ V) (hlam : ∀ k,0 ≤ lam k ∧ lam k ≤ lp) (ψ : ℝ → ℝ) (hψm : Measurable ψ)
    (hψ0 : ∀ u,0 ≤ ψ u) (hψs : ∀ u ≤ vs,ψ u=0) (hψb : ∀ u,ψ u ≤ Ψ)
    (J : (K → ℝ) → K → ℝ) (Jl : (K → ℝ) → K → ℝ)
    (hJ1 : J (fun _ => 1)=lam)
    (hJc : ∀ (c : ℝ) (h : K → ℝ),Measurable h → (∃ B,∀ k,|h k| ≤ B) →
      ∀ k,Jl (fun k' => c-h k') k=3*lam k*c-Jl h k)
    (hJadd : ∀ h1 h2 : K → ℝ,Measurable h1 → (∃ B,∀ k,|h1 k| ≤ B) → Measurable h2 → (∃ B,∀ k,|h2 k| ≤ B) →
      ∀ k,Jl (fun k' => h1 k'+h2 k') k=Jl h1 k+Jl h2 k)
    (hJmass : ∀ (h : K → ℝ) (c : ℝ),Measurable h → (∀ k,|h k| ≤ c) → ∀ k,|Jl h k| ≤ 3*lam k*c)
    (hJpos : ∀ h : K → ℝ,Measurable h → (∃ B,∀ k,|h k| ≤ B) → (∀ k,0 ≤ h k) → ∀ k,0 ≤ Jl h k)
    (hTay : ∀ B : ℝ,∃ CT : ℝ,∀ τ : ℝ,0 ≤ τ → τ ≤ 1 → ∀ b : K → ℝ,Measurable b → (∀ k,|b k| ≤ B) →
      ∀ k,|J (fun k => 1+τ*b k) k-lam k-τ*Jl b k| ≤ CT*τ^2)
    (hacc : ∀ D : ℝ,∃ c0>0,∀ x,0 ≤ x → x ≤ 1 → ∀ k,
      c0 ≤ Jl (fun k => exp (D*x)*ψ (v k)+exp (D*(1-x))*ψ (-v k)) k) :
    ∃ T0>0,∃ T1 ∈ Ioo 0 T0,∃ D : ℝ,∃ f f' : ℝ → ℝ,Continuous f ∧
      ContDiffOn ℝ ∞ f (Iic T1) ∧ ContDiffOn ℝ ∞ f (Ici T1) ∧ (∀ t,t ≠ T1 → HasDerivAt f (f' t) t) ∧
      (∃ F',∀ t,|f' t| ≤ F') ∧
      ∃ ε0>0,∃ τ0>0,∃ κ>0,∀ (e : ℝ → ℝ → K → ℝ) (w : K → ℝ),(∀ t x,Measurable (e t x)) → Measurable w →
        (∀ x k,Continuous fun t => e t x k) → (∀ k,|w k| ≤ ε0) →
        (∀ t,0 ≤ t → t ≤ T0 → ∀ x,0 ≤ x → x ≤ 1 → ∀ k,|e t x k| ≤ ε0) →
        (∀ t ∈ Ioo 0 T0,t ≠ T1 → ∀ x,0 ≤ x → x ≤ 1 → ∀ k,∃ et ex,HasDerivAt (fun s => e s x k) et t ∧
          HasDerivAt (fun y => e t y k) ex x ∧ |et| ≤ ε0 ∧ |ex| ≤ ε0) →
        ∀ τ ∈ Ioc 0 τ0,
          let a : ℝ → ℝ → K → ℝ := fun t x k => 1+τ*(f t-accG D ψ (v k) t x+e t x k+w k)
          (∀ x k,Continuous fun t => a t x k) ∧
          (∀ x,0 ≤ x → x ≤ 1 → ∀ k,1+κ*τ ≤ a 0 x k) ∧ (∀ x,0 ≤ x → x ≤ 1 → ∀ k,a T0 x k ≤ 1-κ*τ) ∧
          ∀ t ∈ Ioo 0 T0,t ≠ T1 → ∀ x,0 ≤ x → x ≤ 1 → ∀ k,∃ dt dx,HasDerivAt (fun s => a s x k) dt t ∧
            HasDerivAt (fun y => a t y k) dx x ∧ ∀ b0 ∈ Icc bm bp,
              -dt+v k*dx+2*b0*(J (a t x) k-lam k*a t x k) ≤ -(κ*τ) := by
  -- the transition function
  set H := Real.smoothTransition
  have hHd : ∀ u,HasDerivAt H (deriv H u) u := fun u =>
    ((Real.smoothTransition.contDiff (n:=1)).differentiable (by norm_num) u).hasDerivAt
  -- constants of the proof
  set P := 4*bp*|lp|+1
  have hbp : 0<bp := hbm.trans_le hbmp
  have hP : 0<P := by positivity
  set D := (2*bp*|lp|+1)/vs
  have hD : 0 ≤ D := by positivity
  have hDvs : D*vs=2*bp*|lp|+1 := by simp only [D]; field_simp
  obtain ⟨c0,hc0,acc⟩ := hacc D
  set m0 := bm*c0
  have hm0 : 0<m0 := mul_pos hbm hc0
  set T1 := 1+1/vs
  have hT1 : 0 ≤ T1 := by positivity
  have hT1p : 0<T1 := by positivity
  set δ := strictδ P m0 T1
  have hδ : 0<δ := strictδ_pos hP hm0 hT1
  set T0 := strictT0 P m0 T1
  have hT10 : T1<T0 := strictT0_gt hP hm0 hT1
  set f := strictF P m0 T1 δ
  set f' := strictF' P m0 T1 δ
  set F1 := δ*(1+1/P)*exp (P*T1)-δ/P
  have hF1 := strict_PF_T1 hP hm0 hT1
  have hF10 := strictF_T1_pos hP hm0 hT1
  set g : ℝ → ℝ → K → ℝ := fun t x k => gProf D (v k) (ψ (v k)) (ψ (-v k)) H t x
  have hΨ : 0 ≤ Ψ := (hψ0 0).trans (hψb 0)
  have gmeas : ∀ t x,Measurable (g t x) := by
    intro t x
    have hfl : Measurable fun k => flight (v k) x := by
      unfold flight
      exact Measurable.ite (measurableSet_lt measurable_const hv) (measurable_const.div hv)
        (measurable_const.div hv)
    simp only [g,gProf]
    exact (((measurable_const.mul (hψm.comp hv)).add (measurable_const.mul (hψm.comp hv.neg)))).mul
      (Real.smoothTransition.continuous.measurable.comp (measurable_const.sub hfl))
  have gzero : ∀ k,|v k| ≤ vs → ∀ t x,g t x k=0 := by
    intro k hk t x
    have h1 : ψ (v k)=0 := hψs _ ((le_abs_self _).trans hk)
    have h2 : ψ (-v k)=0 := hψs _ ((neg_le_abs _).trans hk)
    simp [g,gProf,h1,h2]
  have gnn : ∀ t x k,0 ≤ g t x k := fun t x k =>
    gProf_nonneg (hψ0 _) (hψ0 _) (fun u => Real.smoothTransition.nonneg u) t x
  have gle : ∀ t x,0 ≤ x → x ≤ 1 → ∀ k,g t x k ≤ 2*exp D*Ψ := by
    intro t x hx0 hx1 k
    simp only [g,gProf]
    have e1 : exp (D*x) ≤ exp D := exp_le_exp.mpr (by nlinarith)
    have e2 : exp (D*(1-x)) ≤ exp D := exp_le_exp.mpr (by nlinarith)
    have hH1 := Real.smoothTransition.le_one (t-flight (v k) x)
    have a1 := mul_le_mul e1 (hψb (v k)) (hψ0 _) (exp_pos _).le
    have a2 := mul_le_mul e2 (hψb (-v k)) (hψ0 _) (exp_pos _).le
    have hs : 0 ≤ exp (D*x)*ψ (v k)+exp (D*(1-x))*ψ (-v k) := by
      have := hψ0 (v k); have := hψ0 (-v k); positivity
    calc (exp (D*x)*ψ (v k)+exp (D*(1-x))*ψ (-v k))*H (t-flight (v k) x)
        ≤ (exp (D*x)*ψ (v k)+exp (D*(1-x))*ψ (-v k))*1 := mul_le_mul_of_nonneg_left hH1 hs
      _ ≤ 2*exp D*Ψ := by linarith
  have glate : ∀ t,T1 ≤ t → ∀ x,0 ≤ x → x ≤ 1 →
      g t x=fun k => exp (D*x)*ψ (v k)+exp (D*(1-x))*ψ (-v k) := by
    intro t ht x hx0 hx1; funext k
    by_cases hk : vs<(|v k|)
    · exact gProf_late (fun u hu => Real.smoothTransition.one_of_one_le hu) hvs hk hx0 hx1 ht
    · have h1 : ψ (v k)=0 := hψs _ ((le_abs_self _).trans (not_lt.mp hk))
      have h2 : ψ (-v k)=0 := hψs _ ((neg_le_abs _).trans (not_lt.mp hk))
      simp [g,gProf,h1,h2]
  have fb : ∀ t,0 ≤ t → t ≤ T0 → -δ ≤ f t ∧ f t ≤ F1 := by
    intro t ht0 htT
    by_cases h : t ≤ T1
    · have h1 := (strictF_first hP hm0 hT1 ht0 h).2
      refine ⟨by linarith,?_⟩
      simp only [f,strictF,h,if_true,F1]
      have : exp (P*t) ≤ exp (P*T1) := exp_le_exp.mpr (by nlinarith)
      nlinarith [mul_le_mul_of_nonneg_left this (show 0 ≤ δ*(1+1/P) by positivity)]
    · have hT : F1-m0/2*(T0-T1)=-δ := by
        have := strictF_T0 hP hm0 hT1
        rw [strictF,if_neg (not_le.mpr (strictT0_gt hP hm0 hT1))] at this; exact this
      have hft : f t=F1-m0/2*(t-T1) := by
        show strictF P m0 T1 δ t=_; simp only [strictF,h,if_false]; rfl
      rw [hft]
      constructor
      · have : m0/2*(t-T1) ≤ m0/2*(T0-T1) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        linarith
      · have : 0 ≤ m0/2*(t-T1) := mul_nonneg (by positivity) (by linarith [not_le.mp h])
        linarith
  -- the profile `f`
  have fcont : Continuous f := strictF_continuous hP hm0 hT1
  have fs1 : ContDiffOn ℝ ∞ f (Iic T1) := by
    have : ContDiff ℝ ∞ fun t => δ*(1+1/P)*exp (P*t)-δ/P := by fun_prop
    refine this.contDiffOn.congr fun t ht => ?_
    simp only [f,strictF,if_pos (mem_Iic.mp ht)]
  have fs2 : ContDiffOn ℝ ∞ f (Ici T1) := by
    have : ContDiff ℝ ∞ fun t => F1-m0/2*(t-T1) := by fun_prop
    refine this.contDiffOn.congr fun t ht => ?_
    rcases eq_or_lt_of_le (mem_Ici.mp ht) with h | h
    · subst h; simp only [f,strictF,le_refl,if_true,F1,sub_self,mul_zero,sub_zero]
    · simp only [f,strictF,if_neg (not_le.mpr h),F1]
  have fder : ∀ t,t ≠ T1 → HasDerivAt f (f' t) t := fun t ht => by
    rcases lt_or_gt_of_ne ht with h | h
    · exact strictF_hasDeriv_lt hP hm0 hT1 h
    · exact strictF_hasDeriv_gt hP hm0 hT1 h
  have f'b : ∀ t,|f' t| ≤ P*(δ*(1+1/P)*exp (P*T1))+m0/2 := by
    intro t
    simp only [f',strictF']
    split_ifs with h
    · have : exp (P*t) ≤ exp (P*T1) := exp_le_exp.mpr (by nlinarith)
      rw [abs_of_nonneg (by positivity)]
      have : P*(δ*(1+1/P)*exp (P*t)) ≤ P*(δ*(1+1/P)*exp (P*T1)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left this (by positivity)) hP.le
      linarith [hm0]
    · rw [abs_of_neg (by linarith)]
      have : 0 ≤ P*(δ*(1+1/P)*exp (P*T1)) := by positivity
      linarith
  -- the thresholds
  set B := δ+F1+2*exp D*Ψ+2
  obtain ⟨CT,tay⟩ := hTay B
  set μ0 := min δ m0
  have hμ0 : 0<μ0 := lt_min hδ hm0
  set ε0 := min 1 (min (δ/4) (μ0/(4*(1+|V|+16*bp*|lp|))))
  have hε0 : 0<ε0 := lt_min one_pos (lt_min (by positivity) (by positivity))
  have hε1 : ε0 ≤ 1 := min_le_left _ _
  have hεδ : ε0 ≤ δ/4 := (min_le_right (1:ℝ) _).trans (min_le_left _ _)
  have hεμ : ε0*(4*(1+|V|+16*bp*|lp|)) ≤ μ0 := by
    have := (min_le_right (1:ℝ) (min (δ/4) (μ0/(4*(1+|V|+16*bp*|lp|))))).trans
      (min_le_right (δ/4) (μ0/(4*(1+|V|+16*bp*|lp|))))
    rwa [le_div_iff₀ (by positivity)] at this
  set τ0 := min 1 (μ0/(8*bp*(|CT|)+1))
  have hτ0 : 0<τ0 := lt_min one_pos (by positivity)
  have hτ01 : τ0 ≤ 1 := min_le_left _ _
  have hτμ : τ0*(8*bp*(|CT|)+1) ≤ μ0 := by
    have := min_le_right 1 (μ0/(8*bp*(|CT|)+1))
    rwa [le_div_iff₀ (by positivity)] at this
  set κ := min (δ/2) (μ0/2)
  have hκ : 0<κ := lt_min (by positivity) (by positivity)
  refine ⟨T0,hT1p.trans hT10,T1,⟨hT1p,hT10⟩,D,f,f',fcont,fs1,fs2,fder,⟨_,f'b⟩,ε0,hε0,τ0,hτ0,κ,hκ,?_⟩
  intro e w em wm ec hw he hed τ hτ
  have hτp : 0<τ := hτ.1
  have hτ1 : τ ≤ 1 := hτ.2.trans hτ01
  have hτμ' : τ*(8*bp*(|CT|)+1) ≤ μ0 := (mul_le_mul_of_nonneg_right hτ.2 (by positivity)).trans hτμ
  show (∀ x k,Continuous fun t => 1+τ*(f t-g t x k+e t x k+w k)) ∧
    (∀ x,0 ≤ x → x ≤ 1 → ∀ k,1+κ*τ ≤ 1+τ*(f 0-g 0 x k+e 0 x k+w k)) ∧
    (∀ x,0 ≤ x → x ≤ 1 → ∀ k,1+τ*(f T0-g T0 x k+e T0 x k+w k) ≤ 1-κ*τ) ∧
    ∀ t ∈ Ioo 0 T0,t ≠ T1 → ∀ x,0 ≤ x → x ≤ 1 → ∀ k,∃ dt dx,
      HasDerivAt (fun s => 1+τ*(f s-g s x k+e s x k+w k)) dt t ∧
      HasDerivAt (fun y => 1+τ*(f t-g t y k+e t y k+w k)) dx x ∧ ∀ b0 ∈ Icc bm bp,
        -dt+v k*dx+2*b0*(J (fun k' => 1+τ*(f t-g t x k'+e t x k'+w k')) k-
          lam k*(1+τ*(f t-g t x k+e t x k+w k))) ≤ -(κ*τ)
  have hκδ : κ ≤ δ/2 := min_le_left _ _
  have hκμ : κ ≤ μ0/2 := min_le_right _ _
  refine ⟨?_,?_,?_,?_⟩
  · intro x k
    have hc : Continuous fun t => g t x k := by
      simp only [g,gProf]
      exact continuous_const.mul (Real.smoothTransition.continuous.comp (continuous_id.sub continuous_const))
    exact continuous_const.add (continuous_const.mul (((fcont.sub hc).add (ec x k)).add continuous_const))
  · intro x hx0 hx1 k
    have h0 : g 0 x k=0 := gProf_zero (fun u hu => Real.smoothTransition.zero_of_nonpos hu) hx0 hx1
    have hf0 : f 0=δ := strictF_zero hP hm0 hT1
    have h1 := (abs_le.mp (he 0 le_rfl (hT1.trans hT10.le) x hx0 hx1 k)).1
    have h2 := (abs_le.mp (hw k)).1
    rw [h0,hf0]
    have : κ*τ ≤ τ*(δ-0+e 0 x k+w k) := by nlinarith
    linarith
  · intro x hx0 hx1 k
    have hfT : f T0=-δ := strictF_T0 hP hm0 hT1
    have := gnn T0 x k
    have h1 := (abs_le.mp (he T0 (hT1.trans hT10.le) le_rfl x hx0 hx1 k)).2
    have h2 := (abs_le.mp (hw k)).2
    rw [hfT]
    have : τ*(-δ-g T0 x k+e T0 x k+w k) ≤ -(κ*τ) := by nlinarith
    linarith
  intro t ht htT1 x hx0 hx1 k
  obtain ⟨et,ex,het,hex,het',hex'⟩ := hed t ht htT1 x hx0 hx1 k
  have hg : ∃ gx gt,HasDerivAt (fun y => g t y k) gx x ∧ HasDerivAt (fun s => g s x k) gt t ∧
      v k*gx-gt=D*(|v k|)*g t x k := by
    by_cases hk : vs<(|v k|)
    · have hv0 : v k ≠ 0 := fun e => by rw [e,abs_zero] at hk; linarith
      exact gProf_transport hHd hv0 (fun h => hψs _ (h.le.trans hvs.le))
        (fun h => hψs _ (by linarith)) t x
    · refine ⟨0,0,?_,?_,?_⟩
      · have : (fun y => g t y k)=fun _ => 0 := funext fun y => gzero k (not_lt.mp hk) t y
        rw [this]; exact hasDerivAt_const _ _
      · have : (fun s => g s x k)=fun _ => 0 := funext fun s => gzero k (not_lt.mp hk) s x
        rw [this]; exact hasDerivAt_const _ _
      · rw [gzero k (not_lt.mp hk) t x]; ring
  obtain ⟨gx,gt,hgx,hgt,hid⟩ := hg
  have hf := fder t htT1
  refine ⟨τ*(f' t-gt+et+0),τ*(0-gx+ex+0),
    ((((hf.sub hgt).add het).add (hasDerivAt_const t (w k))).const_mul τ).const_add 1,
    (((((hasDerivAt_const x (f t)).sub hgx).add hex).add (hasDerivAt_const x (w k))).const_mul τ).const_add 1,?_⟩
  intro b0 hb0
  -- the perturbation
  set r : K → ℝ := fun k' => e t x k'+w k'
  have rm : Measurable r := (em t x).add wm
  have rb : ∀ k',|r k'| ≤ 2*ε0 := fun k' => (abs_add_le _ _).trans (by
    linarith [he t ht.1.le ht.2.le x hx0 hx1 k',hw k'])
  have hgb : ∃ B',∀ k',|g t x k'| ≤ B' := ⟨2*exp D*Ψ,fun k' => by
    rw [abs_of_nonneg (gnn t x k')]; exact gle t x hx0 hx1 k'⟩
  have hfg : ∀ k',|f t-g t x k'| ≤ δ+F1+2*exp D*Ψ := by
    intro k'
    have h1 := fb t ht.1.le ht.2.le
    have h2 := gnn t x k'
    have h3 := gle t x hx0 hx1 k'
    rw [abs_le]; constructor <;> linarith
  have hb : ∀ k',|f t-g t x k'+e t x k'+w k'| ≤ B := by
    intro k'
    have := rb k'
    calc |f t-g t x k'+e t x k'+w k'|=|(f t-g t x k')+r k'| := by simp only [r]; ring_nf
      _ ≤ |f t-g t x k'|+|r k'| := abs_add_le _ _
      _ ≤ B := by linarith [hfg k']
  have bm' : Measurable fun k' => f t-g t x k'+e t x k'+w k' :=
    ((measurable_const.sub (gmeas t x)).add (em t x)).add wm
  have hT := tay τ hτp.le hτ1 _ bm' hb k
  have fgm : Measurable fun k' => f t-g t x k' := measurable_const.sub (gmeas t x)
  have hJl : Jl (fun k' => f t-g t x k'+e t x k'+w k') k=3*lam k*f t-Jl (g t x) k+Jl r k := by
    have e1 : (fun k' => f t-g t x k'+e t x k'+w k')=fun k' => (f t-g t x k')+r k' := by
      funext k'; simp only [r]; ring
    rw [e1,hJadd _ _ fgm ⟨_,hfg⟩ rm ⟨_,rb⟩ k,hJc (f t) (g t x) (gmeas t x) hgb k]
  rw [hJl] at hT
  have hJg : 0 ≤ Jl (g t x) k := hJpos _ (gmeas t x) hgb (gnn t x) k
  have hJr : |Jl r k| ≤ 3*lam k*(2*ε0) := hJmass r _ rm rb k
  -- the first variation
  have hl := hlam k
  have hlp : lam k ≤ |lp| := hl.2.trans (le_abs_self _)
  have hμ : 4*b0*lam k ≤ P := by
    have := mul_le_mul hb0.2 hlp hl.1 hbp.le; nlinarith
  have hkg : 0 ≤ (D*(|v k|)-2*b0*lam k)*g t x k := by
    by_cases hk : vs<(|v k|)
    · refine mul_nonneg ?_ (gnn t x k)
      have : D*vs ≤ D*(|v k|) := mul_le_mul_of_nonneg_left hk.le hD
      have : b0*lam k ≤ bp*|lp| := mul_le_mul hb0.2 hlp hl.1 hbp.le
      nlinarith
    · rw [gzero k (not_lt.mp hk) t x]; ring_nf; exact le_refl 0
  have hFV : -f' t+4*b0*lam k*f t-(D*(|v k|)-2*b0*lam k)*g t x k-2*b0*Jl (g t x) k ≤ -μ0 := by
    rcases lt_or_gt_of_ne htT1 with h | h
    · obtain ⟨e1,e2⟩ := strictF_first hP hm0 hT1 ht.1.le h.le
      have := strict_margin_first (δ:=δ) hμ e1 (hδ.le.trans e2) hkg (hbm.le.trans hb0.1) hJg
      have := min_le_left δ m0
      linarith
    · obtain ⟨e1,e2⟩ := strictF_second hP hm0 hT1 h
      have hacc' : c0 ≤ Jl (g t x) k := by
        rw [glate t h.le x hx0 hx1]; exact acc x hx0 hx1 k
      have e1' : f' t=-(bm*c0)/2 := e1
      have e2' : P*f t ≤ bm*c0/2 := e2
      have hμ0' : 0 ≤ 4*b0*lam k := mul_nonneg (mul_nonneg (by norm_num) (hbm.le.trans hb0.1)) hl.1
      have h1 := strict_margin_second (μ:=4*b0*lam k) hμ0' hμ e1' e2' hkg hbm.le hb0.1 hc0.le hacc'
      have h2 : μ0 ≤ bm*c0 := min_le_right δ m0
      exact h1.trans (neg_le_neg h2)
  -- the error of the perturbation
  have hb0p : 0 ≤ b0 := hbm.le.trans hb0.1
  have hvk := hV k
  have herr : -et+v k*ex+2*b0*(Jl r k-lam k*r k) ≤ μ0/4 := by
    have a1 : -et ≤ ε0 := by linarith [(abs_le.mp het').1]
    have a2 : v k*ex ≤ (|V|)*ε0 := by
      calc v k*ex ≤ |(v k*ex)| := le_abs_self _
        _=(|v k|)*(|ex|) := abs_mul _ _
        _ ≤ (|V|)*ε0 := mul_le_mul (hvk.trans (le_abs_self _)) hex' (abs_nonneg _) (abs_nonneg _)
    have a3 : Jl r k-lam k*r k ≤ 8*(|lp|)*ε0 := by
      have q1 := (abs_le.mp hJr).2
      have q2 : -(lam k*r k) ≤ lam k*(2*ε0) := by
        have := mul_le_mul_of_nonneg_left (abs_le.mp (rb k)).1 hl.1
        linarith
      have q3 : 3*lam k*(2*ε0)+lam k*(2*ε0) ≤ 8*(|lp|)*ε0 := by nlinarith
      linarith
    have a4 : 2*b0*(Jl r k-lam k*r k) ≤ 2*bp*(8*(|lp|)*ε0) := by
      rcases le_total 0 (Jl r k-lam k*r k) with h | h
      · exact mul_le_mul (by linarith [hb0.2]) a3 h (by positivity)
      · have : 2*b0*(Jl r k-lam k*r k) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h
        have : 0 ≤ 2*bp*(8*(|lp|)*ε0) := by positivity
        linarith
    nlinarith
  -- assembly
  have hR : J (fun k' => 1+τ*(f t-g t x k'+e t x k'+w k')) k-lam k-τ*(3*lam k*f t-Jl (g t x) k+Jl r k) ≤
      (|CT|)*τ^2 :=
    (le_abs_self _).trans (hT.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)))
  have hRb : 2*b0*(J (fun k' => 1+τ*(f t-g t x k'+e t x k'+w k')) k-lam k-
      τ*(3*lam k*f t-Jl (g t x) k+Jl r k)) ≤ 2*bp*(|CT|)*τ^2 := by
    have := mul_le_mul_of_nonneg_left hR (show 0 ≤ 2*b0 by positivity)
    have h2 : 2*b0*((|CT|)*τ^2) ≤ 2*bp*((|CT|)*τ^2) :=
      mul_le_mul_of_nonneg_right (by linarith [hb0.2]) (by positivity)
    linarith
  have hsmall : 2*bp*(|CT|)*τ^2 ≤ τ*(μ0/4) := by
    have : 8*bp*(|CT|)*τ ≤ μ0 := by nlinarith
    nlinarith
  have e : -(τ*(f' t-gt+et+0))+v k*(τ*(0-gx+ex+0))+2*b0*(J (fun k' => 1+τ*(f t-g t x k'+e t x k'+w k')) k-
      lam k*(1+τ*(f t-g t x k+e t x k+w k)))=
      τ*(-f' t+4*b0*lam k*f t-(D*(|v k|)-2*b0*lam k)*g t x k-2*b0*Jl (g t x) k)+
        τ*(-et+v k*ex+2*b0*(Jl r k-lam k*r k))+
        2*b0*(J (fun k' => 1+τ*(f t-g t x k'+e t x k'+w k')) k-lam k-
          τ*(3*lam k*f t-Jl (g t x) k+Jl r k)) := by
    simp only [r]
    linear_combination (-τ)*hid
  rw [e]
  have h1 := mul_le_mul_of_nonneg_left hFV hτp.le
  have h2 := mul_le_mul_of_nonneg_left herr hτp.le
  have : κ*τ ≤ τ*(μ0/2) := by nlinarith
  linarith

section kernel
open MeasureTheory
variable {K : Type*} [MeasurableSpace K] (μ : K → Measure (K × K × K)) [∀ k,IsFiniteMeasure (μ k)]

theorem retJl_add {h1 h2 : K → ℝ} (m1 : Measurable h1) (b1 : ∃ B,∀ k,|h1 k| ≤ B) (m2 : Measurable h2)
    (b2 : ∃ B,∀ k,|h2 k| ≤ B) (k : K) :
    retJl μ (fun k' => h1 k'+h2 k') k=retJl μ h1 k+retJl μ h2 k := by
  obtain ⟨B1,hB1⟩ := b1; obtain ⟨B2,hB2⟩ := b2
  have I : ∀ h : K → ℝ,Measurable h → (∀ k,|h k| ≤ B1+B2+|B1|+|B2|) →
      Integrable (fun p : K × K × K => h p.1+h p.2.1+h p.2.2) (μ k) := fun h mh hb =>
    ((integrable_leg μ mh hb k Prod.fst measurable_fst).add
      (integrable_leg μ mh hb k (fun p => p.2.1) (measurable_fst.comp measurable_snd))).add
      (integrable_leg μ mh hb k (fun p => p.2.2) (measurable_snd.comp measurable_snd))
  have i1 := I h1 m1 fun k => by
    have := hB1 k; have := abs_nonneg (h2 k); have := hB2 k; have := le_abs_self B1
    have := le_abs_self B2; have := abs_nonneg B1; have := abs_nonneg B2; linarith
  have i2 := I h2 m2 fun k => by
    have := hB2 k; have := abs_nonneg (h1 k); have := hB1 k; have := le_abs_self B1
    have := le_abs_self B2; have := abs_nonneg B1; have := abs_nonneg B2; linarith
  simp only [retJl]
  rw [← integral_add i1 i2]
  congr 1; funext p; ring

theorem retJl_mass {h : K → ℝ} (hh : Measurable h) {c : ℝ} (hc : ∀ k,|h k| ≤ c) (k : K) :
    |retJl μ h k| ≤ 3*(μ k).real univ*c := by
  have hbd : ∀ p : K × K × K,‖h p.1+h p.2.1+h p.2.2‖ ≤ 3*c := fun p => by
    rw [Real.norm_eq_abs]
    exact (abs_add_le _ _).trans (by linarith [abs_add_le (h p.1) (h p.2.1),hc p.1,hc p.2.1,hc p.2.2])
  calc |retJl μ h k| ≤ 3*c*(μ k).real univ := norm_integral_le_of_norm_le_const (ae_of_all _ hbd)
    _=_ := by ring

/-- **le:dir-strict with the perturbation, for the kernel `𝒥`.** -/
theorem dir_strict_kernel_perturb (v : K → ℝ) (hv : Measurable v) {lp bm bp vs Ψ V : ℝ} (hbm : 0<bm)
    (hbmp : bm ≤ bp) (hvs : 0<vs) (hV : ∀ k,|v k| ≤ V) (hlp : ∀ k,(μ k).real univ ≤ lp) (ψ : ℝ → ℝ)
    (hψm : Measurable ψ) (hψ0 : ∀ u,0 ≤ ψ u) (hψs : ∀ u ≤ vs,ψ u=0) (hψb : ∀ u,ψ u ≤ Ψ)
    (hacc : ∀ D : ℝ,∃ c0>0,∀ x,0 ≤ x → x ≤ 1 → ∀ k,
      c0 ≤ retJl μ (fun k => exp (D*x)*ψ (v k)+exp (D*(1-x))*ψ (-v k)) k) :
    ∃ T0>0,∃ T1 ∈ Ioo 0 T0,∃ D : ℝ,∃ f f' : ℝ → ℝ,Continuous f ∧
      ContDiffOn ℝ ∞ f (Iic T1) ∧ ContDiffOn ℝ ∞ f (Ici T1) ∧ (∀ t,t ≠ T1 → HasDerivAt f (f' t) t) ∧
      (∃ F',∀ t,|f' t| ≤ F') ∧
      ∃ ε0>0,∃ τ0>0,∃ κ>0,∀ (e : ℝ → ℝ → K → ℝ) (w : K → ℝ),(∀ t x,Measurable (e t x)) → Measurable w →
        (∀ x k,Continuous fun t => e t x k) → (∀ k,|w k| ≤ ε0) →
        (∀ t,0 ≤ t → t ≤ T0 → ∀ x,0 ≤ x → x ≤ 1 → ∀ k,|e t x k| ≤ ε0) →
        (∀ t ∈ Ioo 0 T0,t ≠ T1 → ∀ x,0 ≤ x → x ≤ 1 → ∀ k,∃ et ex,HasDerivAt (fun s => e s x k) et t ∧
          HasDerivAt (fun y => e t y k) ex x ∧ |et| ≤ ε0 ∧ |ex| ≤ ε0) →
        ∀ τ ∈ Ioc 0 τ0,
          let a : ℝ → ℝ → K → ℝ := fun t x k => 1+τ*(f t-accG D ψ (v k) t x+e t x k+w k)
          (∀ x k,Continuous fun t => a t x k) ∧
          (∀ x,0 ≤ x → x ≤ 1 → ∀ k,1+κ*τ ≤ a 0 x k) ∧ (∀ x,0 ≤ x → x ≤ 1 → ∀ k,a T0 x k ≤ 1-κ*τ) ∧
          ∀ t ∈ Ioo 0 T0,t ≠ T1 → ∀ x,0 ≤ x → x ≤ 1 → ∀ k,∃ dt dx,HasDerivAt (fun s => a s x k) dt t ∧
            HasDerivAt (fun y => a t y k) dx x ∧ ∀ b0 ∈ Icc bm bp,
              -dt+v k*dx+2*b0*(retJ μ (a t x) k-(μ k).real univ*a t x k) ≤ -(κ*τ) := by
  refine dir_strict_perturb v (fun k => (μ k).real univ) hv hbm hbmp hvs hV
    (fun k => ⟨measureReal_nonneg,hlp k⟩) ψ hψm hψ0 hψs hψb (retJ μ) (retJl μ)
    (funext fun k => retJ_one μ k) (fun c h hh hB k => retJl_const_sub μ c hh hB k)
    (fun h1 h2 m1 b1 m2 b2 k => retJl_add μ m1 b1 m2 b2 k) (fun h c hh hc k => retJl_mass μ hh hc k)
    (fun h _ _ hh k => retJl_nonneg μ hh k) (fun B => ?_) hacc
  refine ⟨(3*|B|^2+|B|^3)*lp,fun τ hτ0 hτ1 b hb hB k => ?_⟩
  have hB' : ∀ k,|b k| ≤ |B| := fun k => (hB k).trans (le_abs_self B)
  refine (retJ_taylor μ hb (abs_nonneg B) hB' hτ0 hτ1 k).trans ?_
  have := hlp k
  have : 0 ≤ 3*|B|^2+|B|^3 := by positivity
  gcongr

end kernel

end
end SlabHeat3D
