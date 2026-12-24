import SlabHeat3D.M4Ret2JFr

/-!
# M4, le:dir-strict for the frozen weight `a=1+τb`

`dir_strict_symbol` gives the strict inequality for `a_δ=1+τ(b+δ_bΩ^{2h_b})` for all small `δ_b>0`.
In the frozen form of the return (`S0_frozen`) the term `δ_bΩ^{2h_b}` is an additive error, so the
symbol entering the readout is `a=1+τb`. With `h_b=0` the two differ by the constant `τδ_b`. For
fixed `(t,x,k)` the left side changes by `O(δ_b)` (`retJ_lip`), so letting `δ_b→0` gives the same
inequality for `a`, with the same `κ` (`dir_strict_frozen`).
-/

namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter
noncomputable section
set_option backward.isDefEq.respectTransparency false

section
variable {K : Type*} [MeasurableSpace K] (μ : K → Measure (K × K × K)) [∀ k,IsFiniteMeasure (μ k)]

theorem retJ_integrable {a : K → ℝ} (ha : Measurable a) {B : ℝ} (hB : ∀ k,|a k| ≤ B) (k : K) :
    Integrable (fun q : K × K × K => a q.1*a q.2.1*a q.2.2) (μ k) := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB k)
  refine Integrable.of_bound (((ha.comp measurable_fst).mul (ha.comp (measurable_fst.comp measurable_snd))).mul
    (ha.comp (measurable_snd.comp measurable_snd))).aestronglyMeasurable (B^3) (ae_of_all _ fun q => ?_)
  rw [Real.norm_eq_abs,abs_mul,abs_mul,pow_three]
  exact mul_le_mul (mul_le_mul (hB _) (hB _) (abs_nonneg _) hB0) (hB _) (abs_nonneg _) (by positivity)
    |>.trans_eq (by ring)

/-- **Lipschitz bound of the return kernel**: `|𝒥(a)-𝒥(a')|≤3B^2D\,μ_k(K^3)`. -/
theorem retJ_lip {a a' : K → ℝ} (ha : Measurable a) (ha' : Measurable a') {B D : ℝ} (hB : ∀ k,|a k| ≤ B)
    (hB' : ∀ k,|a' k| ≤ B) (hD : ∀ k,|a k-a' k| ≤ D) (k : K) :
    |retJ μ a k-retJ μ a' k| ≤ 3*B^2*D*(μ k).real univ := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB k)
  rw [retJ,retJ,← integral_sub (retJ_integrable μ ha hB k) (retJ_integrable μ ha' hB' k),← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le_const (ae_of_all _ fun q => ?_)
  rw [Real.norm_eq_abs]
  have e : a q.1*a q.2.1*a q.2.2-a' q.1*a' q.2.1*a' q.2.2=
      (a q.1-a' q.1)*a q.2.1*a q.2.2+a' q.1*(a q.2.1-a' q.2.1)*a q.2.2+a' q.1*a' q.2.1*(a q.2.2-a' q.2.2) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  simp only [abs_mul]
  have t1 := mul_le_mul (mul_le_mul (hD q.1) (hB q.2.1) (abs_nonneg _) ((abs_nonneg _).trans (hD q.1)))
    (hB q.2.2) (abs_nonneg _) (by have := (abs_nonneg _).trans (hD q.1); positivity)
  have t2 := mul_le_mul (mul_le_mul (hB' q.1) (hD q.2.1) (abs_nonneg _) hB0) (hB q.2.2) (abs_nonneg _)
    (by have := (abs_nonneg _).trans (hD q.1); positivity)
  have t3 := mul_le_mul (mul_le_mul (hB' q.1) (hB' q.2.1) (abs_nonneg _) hB0) (hD q.2.2) (abs_nonneg _)
    (by positivity)
  nlinarith
end

theorem le_of_forall_lin {X Y C δ1 : ℝ} (hC : 0 ≤ C) (hδ1 : 0<δ1) (h : ∀ δ ∈ Ioc 0 δ1,X ≤ Y+C*δ) : X ≤ Y := by
  by_contra hXY
  push Not at hXY
  set δ := min δ1 ((X-Y)/(2*(C+1)))
  have hδ : 0<δ := lt_min hδ1 (by have : 0<X-Y := by linarith
                                  positivity)
  have h1 := h δ ⟨hδ,min_le_left _ _⟩
  have h2 : C*δ ≤ (C+1)*((X-Y)/(2*(C+1))) := mul_le_mul (by linarith) (min_le_right _ _) hδ.le (by linarith)
  have h3 : (C+1)*((X-Y)/(2*(C+1)))=(X-Y)/2 := by field_simp
  linarith

variable {ν : ℝ} (p : 0<ν)

set_option maxHeartbeats 4000000 in
/-- **le:dir-strict for the frozen weight** `a=1+τb` (the `δ_b`-term of eq:dir-S removed): the
conclusion of `dir_strict_symbol` with the same `κ`. -/
theorem dir_strict_frozen {bm bp vs Ψ : ℝ} (hbm : 0<bm) (hbmp : bm ≤ bp) (hvs : 0<vs)
    {ψ : ℝ → ℝ} (cψ : Continuous ψ) (hψ0 : ∀ u,0 ≤ ψ u) (hψs : ∀ u ≤ vs,ψ u=0) (hψb : ∀ u,ψ u ≤ Ψ)
    {b0 : SlabWave} (hb0 : 0<ψ (nvel ν b0)) :
    ∃ T0>0,∃ T1 ∈ Set.Ioo 0 T0,∃ b : ℝ → ℝ → SlabWave → ℝ,IsSymbol ν T1 b ∧
      ∃ τ0>0,∃ κ>0,∀ τ ∈ Set.Ioc 0 τ0,
        (∀ x k,Continuous fun t => 1+τ*b t x k) ∧
        (∀ x,0 ≤ x → x ≤ 1 → ∀ k,1+κ*τ ≤ 1+τ*b 0 x k) ∧ (∀ x,0 ≤ x → x ≤ 1 → ∀ k,1+τ*b T0 x k ≤ 1-κ*τ) ∧
        ∀ t ∈ Set.Ioo 0 T0,t ≠ T1 → ∀ x,0 ≤ x → x ≤ 1 → ∀ k,∃ dt dx,HasDerivAt (fun s => 1+τ*b s x k) dt t ∧
          HasDerivAt (fun y => 1+τ*b t y k) dx x ∧ ∀ b' ∈ Set.Icc bm bp,
            -dt+(-nvel ν k)*dx+2*b'*(retJ (retKernel p) (fun k => 1+τ*b t x k) k-loss208 ν k*(1+τ*b t x k)) ≤
              -(κ*τ) := by
  obtain ⟨T0,hT0,T1,hT1,b,hb,δ1,hδ1,τ0,hτ0,κ,hκ,main⟩ := dir_strict_symbol p hbm hbmp hvs cψ hψ0 hψs hψb hb0 0
  refine ⟨T0,hT0,T1,hT1,b,hb,τ0,hτ0,κ,hκ,fun τ hτ => ?_⟩
  have M := fun δ (hδ : δ ∈ Ioc 0 δ1) => main δ hδ τ hτ
  simp only [mul_zero,pow_zero,mul_one] at M
  -- `a_δ=a+τδ`
  have ea : ∀ δ t x k,1+τ*(b t x k+δ)=(1+τ*b t x k)+τ*δ := fun _ _ _ _ => by ring
  simp only [ea] at M
  have hτ0' : 0<τ := hτ.1
  obtain ⟨ι,S,c,d,E,O,hEO,hcd,hbe⟩ := hb
  have bc : ∀ t x,Continuous (b t x) := fun t x => by
    have e : b t x=fun k => ∑ i ∈ S,(c i (t,x)*(Om ν k^2*E i k)+d i (t,x)*(Om ν k*O i k)) := funext (hbe t x)
    rw [e]
    exact continuous_finset_sum _ fun i _ => (continuous_const.mul (((Om_cont ν).pow 2).mul (E i).continuous)).add
      (continuous_const.mul ((Om_cont ν).mul (O i).continuous))
  refine ⟨fun x k => ?_,fun x h0 h1 k => ?_,fun x h0 h1 k => ?_,fun t ht hT x h0 h1 k => ?_⟩
  · have := ((M δ1 ⟨hδ1,le_rfl⟩).1 x k).sub (continuous_const (y:=τ*δ1))
    simpa only [add_sub_cancel_right] using this
  · refine le_of_forall_lin (C:=τ) hτ0'.le hδ1 fun δ hδ => ?_
    have := (M δ hδ).2.1 x h0 h1 k; linarith
  · refine le_of_forall_lin (C:=0) le_rfl hδ1 fun δ hδ => ?_
    have := (M δ hδ).2.2.1 x h0 h1 k; nlinarith [hδ.1]
  · obtain ⟨dt,dx,hdt,hdx,-⟩ := (M δ1 ⟨hδ1,le_rfl⟩).2.2.2 t ht hT x h0 h1 k
    have hdt' := hdt.sub_const (τ*δ1); have hdx' := hdx.sub_const (τ*δ1)
    simp only [add_sub_cancel_right] at hdt' hdx'
    refine ⟨dt,dx,hdt',hdx',fun b' hb' => ?_⟩
    obtain ⟨Bb,hBb⟩ := isCompact_univ.exists_bound_of_continuousOn (bc t x).continuousOn
    set B := 1+τ*(|Bb|+δ1)
    have hab : ∀ k,|b t x k| ≤ |Bb| := fun k => by
      have := hBb k (mem_univ k); rw [Real.norm_eq_abs] at this; exact this.trans (le_abs_self _)
    have hτb : ∀ k,|1+τ*b t x k| ≤ 1+τ*|Bb| := fun k => by
      have := (abs_add_le 1 (τ*b t x k)); rw [abs_one,abs_mul,abs_of_pos hτ0'] at this
      exact this.trans (add_le_add_right (mul_le_mul_of_nonneg_left (hab k) hτ0'.le) _)
    have mb : Measurable fun k => 1+τ*b t x k := (continuous_const.add (continuous_const.mul (bc t x))).measurable
    have hb'0 : 0 ≤ b' := hbm.le.trans hb'.1
    have hl := loss_nonneg208 p k
    set m := (retKernel p k).real univ
    have hm : 0 ≤ m := measureReal_nonneg
    refine le_of_forall_lin (C:=2*b'*(3*B^2*τ*m+loss208 ν k*τ)) (by positivity) hδ1 fun δ hδ => ?_
    obtain ⟨dt',dx',hdt2,hdx2,H⟩ := (M δ hδ).2.2.2 t ht hT x h0 h1 k
    have hdt3 := hdt2.sub_const (τ*δ); have hdx3 := hdx2.sub_const (τ*δ)
    simp only [add_sub_cancel_right] at hdt3 hdx3
    have e1 := hdt3.unique hdt'; have e2 := hdx3.unique hdx'
    subst e1 e2
    have H := H b' hb'
    have hδB : ∀ k,|(1+τ*b t x k)+τ*δ| ≤ B := fun k => by
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_pos (by have := hδ.1; positivity : 0<τ*δ)]
      have := hτb k
      have : τ*δ ≤ τ*δ1 := mul_le_mul_of_nonneg_left hδ.2 hτ0'.le
      simp only [B]; nlinarith
    have h0B : ∀ k,|1+τ*b t x k| ≤ B := fun k => by
      have := hτb k
      have : 0 ≤ τ*δ1 := by positivity
      simp only [B]; nlinarith
    have L := retJ_lip (retKernel p) (mb.add measurable_const) mb hδB h0B
      (D:=τ*δ) (fun k => by have := hδ.1; rw [add_sub_cancel_left,abs_of_pos (by positivity)]) k
    have L' := (abs_le.mp L).1
    have : 2*b'*(retJ (retKernel p) (fun k => 1+τ*b t x k) k-loss208 ν k*(1+τ*b t x k)) ≤
        2*b'*(retJ (retKernel p) (fun k => 1+τ*b t x k+τ*δ) k-loss208 ν k*(1+τ*b t x k+τ*δ))+
          2*b'*(3*B^2*τ*m+loss208 ν k*τ)*δ := by
      have : 3*B^2*(τ*δ)*m=3*B^2*τ*m*δ := by ring
      nlinarith [mul_nonneg hb'0 hl, mul_nonneg (mul_nonneg hb'0 hl) (le_of_lt hδ.1)]
    linarith

end
end SlabHeat3D.EulerSum
