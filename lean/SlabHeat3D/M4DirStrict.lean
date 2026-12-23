import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# M4: the time profile of le:dir-strict

directional.tex, proof of le:dir-strict: "Put `P=4b_+λ_+` and `m_0=b_-c_0`. On `[0,T_1]` solve
`f'=Pf+δ`, `f(0)=δ`, with `δ>0` so small that `Pf(T_1)≤m_0/2`; after `T_1` let `f'=-m_0/2` until
`f=-δ`, at time `T_0`. The expression is at most `-δ` before `T_1` and at most `-m_0` after."

The expression is the first variation `-f'+4b_0λf-(D|v_s|-2b_0λ)g_s-2b_0J_g`.
-/

namespace SlabHeat3D
open Real

noncomputable section

/-- The profile: `f=Ae^{Pt}-δ/P` on `[0,T_1]` (`A=δ(1+1/P)`), then linear with slope `-m_0/2`. -/
def strictF (P m0 T1 δ : ℝ) (t : ℝ) : ℝ :=
  if t ≤ T1 then δ*(1+1/P)*exp (P*t)-δ/P else (δ*(1+1/P)*exp (P*T1)-δ/P)-m0/2*(t-T1)

/-- Its derivative off the corner. -/
def strictF' (P m0 T1 δ : ℝ) (t : ℝ) : ℝ :=
  if t ≤ T1 then P*(δ*(1+1/P)*exp (P*t)) else -m0/2

/-- The choice `δ=m_0/(2(P+1)e^{PT_1})`. -/
def strictδ (P m0 T1 : ℝ) : ℝ := m0/(2*(P+1)*exp (P*T1))

/-- The end time `T_0`, where `f=-δ`. -/
def strictT0 (P m0 T1 : ℝ) : ℝ :=
  T1+2*((strictδ P m0 T1*(1+1/P)*exp (P*T1)-strictδ P m0 T1/P)+strictδ P m0 T1)/m0

variable {P m0 T1 : ℝ} (hP : 0<P) (hm : 0<m0) (hT1 : 0 ≤ T1)
include hP hm hT1

theorem strictδ_pos : 0<strictδ P m0 T1 := by unfold strictδ; positivity

theorem strictF_zero : strictF P m0 T1 (strictδ P m0 T1) 0=strictδ P m0 T1 := by
  simp only [strictF,hT1,if_true,mul_zero,exp_zero,mul_one]
  field_simp; ring

theorem strictF_T1_pos : 0 ≤ strictδ P m0 T1*(1+1/P)*exp (P*T1)-strictδ P m0 T1/P := by
  have hδ := strictδ_pos hP hm hT1
  have h1 : 1 ≤ exp (P*T1) := one_le_exp (by positivity)
  have : strictδ P m0 T1/P ≤ strictδ P m0 T1*(1+1/P) := by
    rw [mul_add,mul_one,mul_one_div]; linarith
  nlinarith [mul_le_mul_of_nonneg_left h1 (show 0 ≤ strictδ P m0 T1*(1+1/P) by positivity)]

theorem strictT0_gt : T1<strictT0 P m0 T1 := by
  have := strictF_T1_pos hP hm hT1
  have hδ := strictδ_pos hP hm hT1
  unfold strictT0; have : 0<2*((strictδ P m0 T1*(1+1/P)*exp (P*T1)-strictδ P m0 T1/P)+strictδ P m0 T1)/m0 := by
    positivity
  linarith

theorem strictF_T0 : strictF P m0 T1 (strictδ P m0 T1) (strictT0 P m0 T1)=-strictδ P m0 T1 := by
  have h := strictT0_gt hP hm hT1
  simp only [strictF,not_le.mpr h,if_false]
  unfold strictT0; field_simp; ring

/-- `Pf(T_1)≤m_0/2`. -/
theorem strict_PF_T1 : P*(strictδ P m0 T1*(1+1/P)*exp (P*T1)-strictδ P m0 T1/P) ≤ m0/2 := by
  have hδ := strictδ_pos hP hm hT1
  have e : P*(strictδ P m0 T1*(1+1/P)*exp (P*T1))=m0/2 := by
    unfold strictδ; field_simp
  have : 0 ≤ P*(strictδ P m0 T1/P) := by positivity
  nlinarith

theorem strictF_continuous : Continuous (strictF P m0 T1 (strictδ P m0 T1)) := by
  unfold strictF
  refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const ?_
  intro t ht; rw [ht]; ring

theorem strictF_hasDeriv_lt {t : ℝ} (ht : t<T1) :
    HasDerivAt (strictF P m0 T1 (strictδ P m0 T1)) (strictF' P m0 T1 (strictδ P m0 T1) t) t := by
  have hd : HasDerivAt (fun s => strictδ P m0 T1*(1+1/P)*exp (P*s)-strictδ P m0 T1/P)
      (P*(strictδ P m0 T1*(1+1/P)*exp (P*t))) t := by
    have := ((hasDerivAt_id t).const_mul P).exp.const_mul (strictδ P m0 T1*(1+1/P))
    convert this.sub_const (strictδ P m0 T1/P) using 1; simp; ring
  have ev : strictF P m0 T1 (strictδ P m0 T1) =ᶠ[nhds t]
      fun s => strictδ P m0 T1*(1+1/P)*exp (P*s)-strictδ P m0 T1/P := by
    filter_upwards [Iio_mem_nhds ht] with s hs
    have hs' : s ≤ T1 := le_of_lt hs
    simp only [strictF,hs',if_true]
  rw [strictF',if_pos ht.le]
  exact hd.congr_of_eventuallyEq ev

theorem strictF_hasDeriv_gt {t : ℝ} (ht : T1<t) :
    HasDerivAt (strictF P m0 T1 (strictδ P m0 T1)) (strictF' P m0 T1 (strictδ P m0 T1) t) t := by
  have hd : HasDerivAt (fun s => (strictδ P m0 T1*(1+1/P)*exp (P*T1)-strictδ P m0 T1/P)-m0/2*(s-T1))
      (-m0/2) t := by
    have := ((hasDerivAt_id t).sub_const T1).const_mul (m0/2)
    convert (hasDerivAt_const t (strictδ P m0 T1*(1+1/P)*exp (P*T1)-strictδ P m0 T1/P)).sub this using 1
    simp; ring
  have ev : strictF P m0 T1 (strictδ P m0 T1) =ᶠ[nhds t]
      fun s => (strictδ P m0 T1*(1+1/P)*exp (P*T1)-strictδ P m0 T1/P)-m0/2*(s-T1) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    have hs' : ¬ s ≤ T1 := not_le.mpr hs
    simp only [strictF,hs',if_false]
  rw [strictF',if_neg (not_le.mpr ht)]
  exact hd.congr_of_eventuallyEq ev

/-- On `[0,T_1]`: `f'=Pf+δ` and `f≥δ`. -/
theorem strictF_first {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ T1) :
    strictF' P m0 T1 (strictδ P m0 T1) t=P*strictF P m0 T1 (strictδ P m0 T1) t+strictδ P m0 T1 ∧
      strictδ P m0 T1 ≤ strictF P m0 T1 (strictδ P m0 T1) t := by
  have hδ := strictδ_pos hP hm hT1
  simp only [strictF,strictF',ht,if_true]
  constructor
  · field_simp; ring
  · have h1 : 1 ≤ exp (P*t) := one_le_exp (by positivity)
    have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ strictδ P m0 T1*(1+1/P) by positivity)
    have e : strictδ P m0 T1*(1+1/P)=strictδ P m0 T1+strictδ P m0 T1/P := by ring
    nlinarith

/-- After `T_1`: `f'=-m_0/2` and `Pf≤m_0/2`. -/
theorem strictF_second {t : ℝ} (ht : T1<t) :
    strictF' P m0 T1 (strictδ P m0 T1) t=-m0/2 ∧ P*strictF P m0 T1 (strictδ P m0 T1) t ≤ m0/2 := by
  have ht' : ¬ t ≤ T1 := not_le.mpr ht
  simp only [strictF,strictF',ht',if_false,true_and]
  have := strict_PF_T1 hP hm hT1
  have : 0 ≤ P*(m0/2*(t-T1)) := by have : 0<t-T1 := by linarith
                                   positivity
  nlinarith

omit hP hm hT1 in
/-- **The margin of the first variation.** At a point with `0≤μ≤P` (`μ=4b_0λ`), `g≥0`,
`κ_g g≥0` (`κ_g=D|v_s|-2b_0λ`, nonnegative where `g>0`) and `J_g≥0`: on `[0,T_1]` the expression
`-f'+μf-κ_gg-2b_0J_g` is at most `-δ`; after `T_1`, if also `J_g≥c_0` and `b_0≥b_-`, it is at most
`-m_0`, `m_0=b_-c_0`. -/
theorem strict_margin_first {P δ f f' μ kg g b0 Jg : ℝ} (hμ : μ ≤ P) (hf' : f'=P*f+δ)
    (hf : 0 ≤ f) (hkg : 0 ≤ kg*g) (hb0 : 0 ≤ b0) (hJ : 0 ≤ Jg) :
    -f'+μ*f-kg*g-2*b0*Jg ≤ -δ := by
  have : μ*f ≤ P*f := mul_le_mul_of_nonneg_right hμ hf
  nlinarith [mul_nonneg hb0 hJ]

omit hP hm hT1 in
theorem strict_margin_second {P f f' μ kg g b0 bm c0 Jg : ℝ} (hμ0 : 0 ≤ μ) (hμ : μ ≤ P)
    (hf' : f'=-(bm*c0)/2) (hf : P*f ≤ bm*c0/2) (hkg : 0 ≤ kg*g) (hbm : 0 ≤ bm) (hb : bm ≤ b0)
    (hc0 : 0 ≤ c0) (hJ : c0 ≤ Jg) :
    -f'+μ*f-kg*g-2*b0*Jg ≤ -(bm*c0) := by
  have h1 : μ*f ≤ bm*c0/2 := by
    rcases le_or_gt 0 f with h | h
    · exact (mul_le_mul_of_nonneg_right hμ h).trans hf
    · nlinarith [mul_nonneg hbm hc0]
  have h2 : bm*c0 ≤ b0*Jg := mul_le_mul hb hJ hc0 (hbm.trans hb)
  rw [hf']; nlinarith

/-- The remaining flight time to the face in the direction of `v`: `(1-x)/v` for `v>0`, `-x/v` for
`v<0`. -/
def flight (v x : ℝ) : ℝ := if 0<v then (1-x)/v else -x/v

/-- The access profile `g=(e^{Dx}ψ_++e^{D(1-x)}ψ_-)H(t-d(x))`, at one `(s,k)` with `ψ_±=ψ_±(v_s(k))`. -/
def gProf (D v ψp ψm : ℝ) (H : ℝ → ℝ) (t x : ℝ) : ℝ :=
  (exp (D*x)*ψp+exp (D*(1-x))*ψm)*H (t-flight v x)

omit hP hm hT1 in
/-- **The transport identity** `(v∂_x-∂_t)g=D|v|g`, from `v∂_xd=-1`. The support of `ψ_+` is in
`v>v_*>0`, so `ψ_-(v)=0` for `v>0` and `ψ_+(v)=0` for `v<0`. -/
theorem gProf_transport {D v ψp ψm : ℝ} {H H' : ℝ → ℝ} (hH : ∀ u,HasDerivAt H (H' u) u)
    (hv : v ≠ 0) (hsp : v<0 → ψp=0) (hsm : 0<v → ψm=0) (t x : ℝ) :
    ∃ gx gt,HasDerivAt (fun y => gProf D v ψp ψm H t y) gx x ∧
      HasDerivAt (fun s => gProf D v ψp ψm H s x) gt t ∧ v*gx-gt=D*(|v|)*gProf D v ψp ψm H t x := by
  rcases lt_or_gt_of_ne hv with hneg | hpos
  · -- `v<0`: `g=e^{D(1-x)}ψ_-H(t+x/v)`
    have hp := hsp hneg
    have hfl : ∀ y,flight v y=-y/v := fun y => by simp [flight,not_lt.mpr hneg.le]
    have e : ∀ s y,gProf D v ψp ψm H s y=exp (D*(1-y))*ψm*H (s-(-y/v)) := fun s y => by
      simp [gProf,hfl,hp]
    simp only [e]
    have d1 : HasDerivAt (fun y => exp (D*(1-y))*ψm*H (t-(-y/v)))
        ((exp (D*(1-x))*(D*(-1)))*ψm*H (t-(-x/v))+exp (D*(1-x))*ψm*(H' (t-(-x/v))*(1/v))) x := by
      have h1 : HasDerivAt (fun y => exp (D*(1-y))) (exp (D*(1-x))*(D*(-1))) x := by
        have := (((hasDerivAt_id x).const_sub 1).const_mul D).exp
        simpa using this
      have h2 : HasDerivAt (fun y => t-(-y/v)) (1/v) x := by
        have := ((hasDerivAt_id x).neg.div_const v).const_sub t
        convert this using 1; simp; ring
      exact (h1.mul_const ψm).mul ((hH _).comp x h2)
    have d2 : HasDerivAt (fun s => exp (D*(1-x))*ψm*H (s-(-x/v))) (exp (D*(1-x))*ψm*(H' (t-(-x/v))*1)) t := by
      have h2 : HasDerivAt (fun s => s-(-x/v)) 1 t := (hasDerivAt_id t).sub_const _
      exact ((hH _).comp t h2).const_mul _
    refine ⟨_,_,d1,d2,?_⟩
    rw [abs_of_neg hneg]; field_simp; ring
  · -- `v>0`: `g=e^{Dx}ψ_+H(t-(1-x)/v)`
    have hm' := hsm hpos
    have hfl : ∀ y,flight v y=(1-y)/v := fun y => by simp [flight,hpos]
    have e : ∀ s y,gProf D v ψp ψm H s y=exp (D*y)*ψp*H (s-(1-y)/v) := fun s y => by
      simp [gProf,hfl,hm']
    simp only [e]
    have d1 : HasDerivAt (fun y => exp (D*y)*ψp*H (t-(1-y)/v))
        ((exp (D*x)*D)*ψp*H (t-(1-x)/v)+exp (D*x)*ψp*(H' (t-(1-x)/v)*(1/v))) x := by
      have h1 : HasDerivAt (fun y => exp (D*y)) (exp (D*x)*D) x := by
        simpa using ((hasDerivAt_id x).const_mul D).exp
      have h2 : HasDerivAt (fun y => t-(1-y)/v) (1/v) x := by
        have := (((hasDerivAt_id x).const_sub 1).div_const v).const_sub t
        convert this using 1; field_simp
      exact (h1.mul_const ψp).mul ((hH _).comp x h2)
    have d2 : HasDerivAt (fun s => exp (D*x)*ψp*H (s-(1-x)/v)) (exp (D*x)*ψp*(H' (t-(1-x)/v)*1)) t := by
      have h2 : HasDerivAt (fun s => s-(1-x)/v) 1 t := (hasDerivAt_id t).sub_const _
      exact ((hH _).comp t h2).const_mul _
    refine ⟨_,_,d1,d2,?_⟩
    rw [abs_of_pos hpos]; field_simp; ring

omit hP hm hT1 in
/-- `g(0)=0` on the slab: the flight time is nonnegative and `H=0` on `(-∞,0]`. -/
theorem gProf_zero {D v ψp ψm : ℝ} {H : ℝ → ℝ} (hH0 : ∀ u ≤ 0,H u=0) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    gProf D v ψp ψm H 0 x=0 := by
  have : 0 ≤ flight v x := by
    unfold flight; split_ifs with h
    · exact div_nonneg (by linarith) h.le
    · rcases eq_or_lt_of_le (not_lt.mp h) with h' | h'
      · simp [h']
      · exact div_nonneg_of_nonpos (by linarith) h'.le
  have h0 := hH0 (-flight v x) (by linarith)
  simp [gProf,h0]

omit hP hm hT1 in
/-- After `T_1=1+1/v_*` every ray reaching a face has done so: for `|v|>v_*` (the support of `ψ_±`),
`g=g^0=e^{Dx}ψ_++e^{D(1-x)}ψ_-`. -/
theorem gProf_late {D v ψp ψm vs : ℝ} {H : ℝ → ℝ} (hH1 : ∀ u,1 ≤ u → H u=1) (hvs : 0<vs) (hv : vs<(|v|))
    {x t : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (ht : 1+1/vs ≤ t) :
    gProf D v ψp ψm H t x=exp (D*x)*ψp+exp (D*(1-x))*ψm := by
  have hv0 : 0<(|v|) := hvs.trans hv
  have hfl : flight v x ≤ 1/vs := by
    have h1 : 1/(|v|) ≤ 1/vs := one_div_le_one_div_of_le hvs hv.le
    unfold flight; split_ifs with h
    · rw [abs_of_pos h] at h1
      calc (1-x)/v ≤ 1/v := div_le_div_of_nonneg_right (by linarith) h.le
        _ ≤ _ := h1
    · have hn : v<0 := lt_of_le_of_ne (not_lt.mp h) (fun e => by simp [e] at hv0)
      rw [abs_of_neg hn] at h1
      calc -x/v=x/(-v) := by rw [neg_div,div_neg]
        _ ≤ 1/(-v) := div_le_div_of_nonneg_right hx1 (by linarith)
        _ ≤ _ := h1
  simp [gProf,hH1 (t-flight v x) (by linarith)]

omit hP hm hT1 in
theorem gProf_nonneg {D v ψp ψm : ℝ} {H : ℝ → ℝ} (hp : 0 ≤ ψp) (hm' : 0 ≤ ψm) (hH : ∀ u,0 ≤ H u) (t x : ℝ) :
    0 ≤ gProf D v ψp ψm H t x := by
  unfold gProf; have := hH (t-flight v x); positivity

end
end SlabHeat3D
