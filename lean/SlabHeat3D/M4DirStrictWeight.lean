import SlabHeat3D.M4DirStrict
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# M4: le:dir-strict, the weight before its approximation by a symbol

directional.tex, le:dir-strict and its proof up to "Approximate `g` … by a symbol". The collision
functional `𝒥` acts on one `(t,x)` slice `K→ℝ` of a weight (`K` the wave numbers with their signs);
we use only the properties the proof uses: `𝒥(1)=λ`, its first variation `J` is linear with
`J_1=3λ` and `J_g≥0` for `g≥0`, the uniform second-order Taylor remainder on bounded weights, and
le:dir-access `J_{g^0}≥c_0` for every `D`. The conclusion is the strict inequality for
`a=1+τ(f-g)`, uniformly in `b_0∈[b_-,b_+]`.
-/

namespace SlabHeat3D
open Real Set

noncomputable section

set_option maxHeartbeats 1000000 in
/-- **le:dir-strict** (for the weight `a=1+τ(f-g)`). -/
theorem dir_strict_weight {K : Type*} [MeasurableSpace K] (v lam : K → ℝ) (hv : Measurable v)
    {lp bm bp vs Ψ : ℝ} (hbm : 0<bm) (hbmp : bm ≤ bp)
    (hvs : 0<vs) (hlam : ∀ k,0 ≤ lam k ∧ lam k ≤ lp) (ψ : ℝ → ℝ) (hψm : Measurable ψ) (hψ0 : ∀ u,0 ≤ ψ u)
    (hψs : ∀ u ≤ vs,ψ u=0) (hψb : ∀ u,ψ u ≤ Ψ)
    (J : (K → ℝ) → K → ℝ) (Jl : (K → ℝ) → K → ℝ)
    (hJ1 : J (fun _ => 1)=lam)
    (hJc : ∀ (c : ℝ) (h : K → ℝ),Measurable h → (∃ B,∀ k,|h k| ≤ B) →
      ∀ k,Jl (fun k' => c-h k') k=3*lam k*c-Jl h k)
    (hJpos : ∀ h : K → ℝ,Measurable h → (∃ B,∀ k,|h k| ≤ B) → (∀ k,0 ≤ h k) → ∀ k,0 ≤ Jl h k)
    (hTay : ∀ B : ℝ,∃ CT : ℝ,∀ τ : ℝ,0 ≤ τ → τ ≤ 1 → ∀ b : K → ℝ,Measurable b → (∀ k,|b k| ≤ B) →
      ∀ k,|J (fun k => 1+τ*b k) k-lam k-τ*Jl b k| ≤ CT*τ^2)
    (hacc : ∀ D : ℝ,∃ c0>0,∀ x,0 ≤ x → x ≤ 1 → ∀ k,
      c0 ≤ Jl (fun k => exp (D*x)*ψ (v k)+exp (D*(1-x))*ψ (-v k)) k) :
    ∃ T0>0,∃ ξ0>0,∃ T1 ∈ Ioo 0 T0,∃ a : ℝ → ℝ → K → ℝ,(∀ x k,Continuous fun t => a t x k) ∧
      (∀ x,0 ≤ x → x ≤ 1 → ∀ k,1+ξ0 ≤ a 0 x k) ∧ (∀ x,0 ≤ x → x ≤ 1 → ∀ k,a T0 x k ≤ 1-ξ0) ∧
      ∀ t ∈ Ioo 0 T0,t ≠ T1 → ∀ x,0 ≤ x → x ≤ 1 → ∀ k,∃ dt dx,HasDerivAt (fun s => a s x k) dt t ∧
        HasDerivAt (fun y => a t y k) dx x ∧ ∀ b0 ∈ Icc bm bp,
          -dt+v k*dx+2*b0*(J (a t x) k-lam k*a t x k) ≤ -ξ0 := by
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
  -- `g` vanishes where `|v|≤v_*`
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
    have hH0 := Real.smoothTransition.nonneg (t-flight (v k) x)
    have a1 := mul_le_mul e1 (hψb (v k)) (hψ0 _) (exp_pos _).le
    have a2 := mul_le_mul e2 (hψb (-v k)) (hψ0 _) (exp_pos _).le
    have hs : 0 ≤ exp (D*x)*ψ (v k)+exp (D*(1-x))*ψ (-v k) := by
      have := hψ0 (v k); have := hψ0 (-v k); positivity
    calc (exp (D*x)*ψ (v k)+exp (D*(1-x))*ψ (-v k))*H (t-flight (v k) x)
        ≤ (exp (D*x)*ψ (v k)+exp (D*(1-x))*ψ (-v k))*1 := mul_le_mul_of_nonneg_left hH1 hs
      _ ≤ 2*exp D*Ψ := by linarith
  -- `g=g^0` after `T_1`
  have glate : ∀ t,T1 ≤ t → ∀ x,0 ≤ x → x ≤ 1 →
      g t x=fun k => exp (D*x)*ψ (v k)+exp (D*(1-x))*ψ (-v k) := by
    intro t ht x hx0 hx1; funext k
    by_cases hk : vs<(|v k|)
    · exact gProf_late (fun u hu => Real.smoothTransition.one_of_one_le hu) hvs hk hx0 hx1 ht
    · have h1 : ψ (v k)=0 := hψs _ ((le_abs_self _).trans (not_lt.mp hk))
      have h2 : ψ (-v k)=0 := hψs _ ((neg_le_abs _).trans (not_lt.mp hk))
      simp [g,gProf,h1,h2]
  -- bounds of `f` on `[0,T_0]`
  have fb : ∀ t,0 ≤ t → t ≤ T0 → -δ ≤ f t ∧ f t ≤ F1 := by
    intro t ht0 htT
    by_cases h : t ≤ T1
    · have h1 := (strictF_first hP hm0 hT1 ht0 h).2
      refine ⟨by linarith,?_⟩
      simp only [f,strictF,h,if_true,F1]
      have : exp (P*t) ≤ exp (P*T1) := exp_le_exp.mpr (by nlinarith)
      nlinarith [mul_le_mul_of_nonneg_left this (show 0 ≤ δ*(1+1/P) by positivity)]
    · have hT0' : ¬ T0 ≤ T1 := not_le.mpr hT10
      have hT : F1-m0/2*(T0-T1)=-δ := by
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
  set B := δ+F1+2*exp D*Ψ
  obtain ⟨CT,tay⟩ := hTay B
  set μ0 := min δ m0
  have hμ0 : 0<μ0 := lt_min hδ hm0
  set τ := min 1 (μ0/(4*bp*(|CT|)+1))
  have hτ : 0<τ := lt_min one_pos (by positivity)
  have hτ1 : τ ≤ 1 := min_le_left _ _
  have hτμ : τ*(4*bp*(|CT|)+1) ≤ μ0 := by
    have := min_le_right 1 (μ0/(4*bp*(|CT|)+1))
    rwa [le_div_iff₀ (by positivity)] at this
  set ξ0 := τ*min δ (μ0/2)
  have hξ0 : 0<ξ0 := mul_pos hτ (lt_min hδ (by linarith))
  have hξδ : ξ0 ≤ τ*δ := mul_le_mul_of_nonneg_left (min_le_left _ _) hτ.le
  have hξμ : ξ0 ≤ τ*(μ0/2) := mul_le_mul_of_nonneg_left (min_le_right _ _) hτ.le
  refine ⟨T0,hT1p.trans hT10,ξ0,hξ0,T1,⟨hT1p,hT10⟩,fun t x k => 1+τ*(f t-g t x k),?_,?_,?_,?_⟩
  · intro x k
    have hc : Continuous fun t => g t x k := by
      simp only [g,gProf]
      exact continuous_const.mul (Real.smoothTransition.continuous.comp (continuous_id.sub continuous_const))
    exact continuous_const.add (continuous_const.mul ((strictF_continuous hP hm0 hT1).sub hc))
  · intro x hx0 hx1 k
    have h0 : g 0 x k=0 := gProf_zero (fun u hu => Real.smoothTransition.zero_of_nonpos hu) hx0 hx1
    have hf0 : f 0=δ := strictF_zero hP hm0 hT1
    simp only [h0,hf0,sub_zero]; linarith
  · intro x hx0 hx1 k
    have hfT : f T0=-δ := strictF_T0 hP hm0 hT1
    have := gnn T0 x k
    simp only [hfT]; nlinarith
  intro t ht htT1 x hx0 hx1 k
  -- the derivatives of `g`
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
  -- the derivative of `f`
  have hf : HasDerivAt f (f' t) t := by
    rcases lt_or_gt_of_ne htT1 with h | h
    · exact strictF_hasDeriv_lt hP hm0 hT1 h
    · exact strictF_hasDeriv_gt hP hm0 hT1 h
  refine ⟨τ*(f' t-gt),τ*(0-gx),((hf.sub hgt).const_mul τ).const_add 1,
    (((hasDerivAt_const x (f t)).sub hgx).const_mul τ).const_add 1,?_⟩
  intro b0 hb0
  -- the Taylor step
  have hb : ∀ k',|f t-g t x k'| ≤ B := by
    intro k'
    have h1 := fb t ht.1.le ht.2.le
    have h2 := gnn t x k'
    have h3 := gle t x hx0 hx1 k'
    rw [abs_le]; constructor <;> linarith
  have hgb : ∃ B',∀ k',|g t x k'| ≤ B' := ⟨2*exp D*Ψ,fun k' => by
    rw [abs_of_nonneg (gnn t x k')]; exact gle t x hx0 hx1 k'⟩
  have hT := tay τ hτ.le hτ1 (fun k' => f t-g t x k') (measurable_const.sub (gmeas t x)) hb k
  have hJl : Jl (fun k' => f t-g t x k') k=3*lam k*f t-Jl (g t x) k := hJc (f t) (g t x) (gmeas t x) hgb k
  rw [hJl] at hT
  have hJg : 0 ≤ Jl (g t x) k := hJpos _ (gmeas t x) hgb (gnn t x) k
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
  -- assembly
  have hR : J (fun k' => 1+τ*(f t-g t x k')) k-lam k-τ*(3*lam k*f t-Jl (g t x) k) ≤ (|CT|)*τ^2 :=
    (le_abs_self _).trans (hT.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)))
  have hb0p : 0 ≤ b0 := hbm.le.trans hb0.1
  have hRb : 2*b0*(J (fun k' => 1+τ*(f t-g t x k')) k-lam k-τ*(3*lam k*f t-Jl (g t x) k)) ≤
      2*bp*(|CT|)*τ^2 := by
    have := mul_le_mul_of_nonneg_left hR (show 0 ≤ 2*b0 by positivity)
    have h2 : 2*b0*((|CT|)*τ^2) ≤ 2*bp*((|CT|)*τ^2) :=
      mul_le_mul_of_nonneg_right (by linarith [hb0.2]) (by positivity)
    linarith
  have hsmall : 2*bp*(|CT|)*τ^2 ≤ τ*(μ0/2) := by
    have : 4*bp*(|CT|)*τ ≤ μ0 := by nlinarith
    nlinarith
  have e : -(τ*(f' t-gt))+v k*(τ*(0-gx))+2*b0*(J (fun k' => 1+τ*(f t-g t x k')) k-lam k*(1+τ*(f t-g t x k)))=
      τ*(-f' t+4*b0*lam k*f t-(D*(|v k|)-2*b0*lam k)*g t x k-2*b0*Jl (g t x) k)+
        2*b0*(J (fun k' => 1+τ*(f t-g t x k')) k-lam k-τ*(3*lam k*f t-Jl (g t x) k)) := by
    linear_combination (-τ)*hid
  show -(τ*(f' t-gt))+v k*(τ*(0-gx))+2*b0*(J (fun k' => 1+τ*(f t-g t x k')) k-lam k*(1+τ*(f t-g t x k))) ≤ -ξ0
  rw [e]
  have := mul_le_mul_of_nonneg_left hFV hτ.le
  linarith

end
end SlabHeat3D
