import SlabHeat3D.M4DirStrictWeight
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# M4: the weighted return `𝒥` from a nonnegative kernel

directional.tex, after (eq:dir-J): "`𝒥(1)=λ`; since the measure is nonnegative with mass `λ(k)`,
`𝒥` is Lipschitz with a uniform second-order Taylor remainder on uniformly bounded weights. Its first
variation at `a=1` in the direction `g` is `J_g=…∑_{i=1}^3g_{σ_i}(k_i)…`, `J_1=3λ`, and `J_g≥0` for
`g≥0`." Here the measure is a family `μ_k` of finite nonnegative measures on the triples of new legs
(labels `K` carry the signs `σ_i`), `𝒥(a)(k)=∫a(p_1)a(p_2)a(p_3)dμ_k`, `λ(k)=μ_k(K³)`. With these,
le:dir-strict holds for every such kernel with the accessibility of le:dir-access.
-/

namespace SlabHeat3D
open MeasureTheory Set Real

noncomputable section

variable {K : Type*} [MeasurableSpace K]

/-- `𝒥(a)(k)=∫a(p_1)a(p_2)a(p_3)dμ_k`. -/
def retJ (μ : K → Measure (K × K × K)) (a : K → ℝ) (k : K) : ℝ := ∫ p,a p.1*a p.2.1*a p.2.2 ∂μ k

/-- The first variation `J_b(k)=∫(b(p_1)+b(p_2)+b(p_3))dμ_k`. -/
def retJl (μ : K → Measure (K × K × K)) (b : K → ℝ) (k : K) : ℝ := ∫ p,(b p.1+b p.2.1+b p.2.2) ∂μ k

variable (μ : K → Measure (K × K × K)) [∀ k,IsFiniteMeasure (μ k)]

theorem integrable_leg {b : K → ℝ} (hb : Measurable b) {B : ℝ} (hB : ∀ k,|b k| ≤ B) (k : K)
    (f : K × K × K → K) (hf : Measurable f) : Integrable (fun p => b (f p)) (μ k) :=
  Integrable.of_bound (hb.comp hf).aestronglyMeasurable B
    (ae_of_all _ fun p => by rw [Real.norm_eq_abs]; exact hB _)

theorem retJ_one (k : K) : retJ μ (fun _ => 1) k=(μ k).real univ := by
  simp [retJ]

/-- `J_{c-h}=3λc-J_h`. -/
theorem retJl_const_sub (c : ℝ) {h : K → ℝ} (hh : Measurable h) (hB : ∃ B,∀ k,|h k| ≤ B) (k : K) :
    retJl μ (fun k' => c-h k') k=3*(μ k).real univ*c-retJl μ h k := by
  obtain ⟨B,hB⟩ := hB
  have i1 := integrable_leg μ hh hB k Prod.fst measurable_fst
  have i2 := integrable_leg μ hh hB k (fun p => p.2.1) (measurable_fst.comp measurable_snd)
  have i3 := integrable_leg μ hh hB k (fun p => p.2.2) (measurable_snd.comp measurable_snd)
  have e : (fun p : K × K × K => (c-h p.1)+(c-h p.2.1)+(c-h p.2.2))=
      fun p => 3*c-(h p.1+h p.2.1+h p.2.2) := funext fun p => by ring
  have i : Integrable (fun p : K × K × K => h p.1+h p.2.1+h p.2.2) (μ k) := (i1.add i2).add i3
  simp only [retJl]
  rw [e,integral_sub (integrable_const _) i,integral_const]
  simp [smul_eq_mul]; ring

omit [∀ k,IsFiniteMeasure (μ k)] in
theorem retJl_nonneg {h : K → ℝ} (hh : ∀ k,0 ≤ h k) (k : K) : 0 ≤ retJl μ h k :=
  integral_nonneg fun p => by have := hh p.1; have := hh p.2.1; have := hh p.2.2; positivity

/-- **The second-order Taylor remainder**: `|𝒥(1+τb)-λ-τJ_b|≤(3B²+B³)λτ²` for `0≤τ≤1`, `|b|≤B`. -/
theorem retJ_taylor {b : K → ℝ} (hb : Measurable b) {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ k,|b k| ≤ B) {τ : ℝ}
    (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (k : K) :
    |retJ μ (fun k' => 1+τ*b k') k-(μ k).real univ-τ*retJl μ b k| ≤ (3*B^2+B^3)*(μ k).real univ*τ^2 := by
  have m1 : Measurable fun p : K × K × K => b p.1 := hb.comp measurable_fst
  have m2 : Measurable fun p : K × K × K => b p.2.1 := hb.comp (measurable_fst.comp measurable_snd)
  have m3 : Measurable fun p : K × K × K => b p.2.2 := hb.comp (measurable_snd.comp measurable_snd)
  have i1 := integrable_leg μ hb hB k Prod.fst measurable_fst
  have i2 := integrable_leg μ hb hB k (fun p => p.2.1) (measurable_fst.comp measurable_snd)
  have i3 := integrable_leg μ hb hB k (fun p => p.2.2) (measurable_snd.comp measurable_snd)
  have iS : Integrable (fun p : K × K × K => b p.1+b p.2.1+b p.2.2) (μ k) := (i1.add i2).add i3
  have iP : Integrable (fun p : K × K × K => (1+τ*b p.1)*(1+τ*b p.2.1)*(1+τ*b p.2.2)) (μ k) := by
    refine Integrable.of_bound (((measurable_const.add (measurable_const.mul m1)).mul
      (measurable_const.add (measurable_const.mul m2))).mul
      (measurable_const.add (measurable_const.mul m3))).aestronglyMeasurable ((1+B)^3)
      (ae_of_all _ fun p => ?_)
    have a1 : |1+τ*b p.1| ≤ 1+B := (abs_add_le _ _).trans (by
      rw [abs_one,abs_mul,abs_of_nonneg hτ0]; nlinarith [hB p.1,abs_nonneg (b p.1)])
    have a2 : |1+τ*b p.2.1| ≤ 1+B := (abs_add_le _ _).trans (by
      rw [abs_one,abs_mul,abs_of_nonneg hτ0]; nlinarith [hB p.2.1,abs_nonneg (b p.2.1)])
    have a3 : |1+τ*b p.2.2| ≤ 1+B := (abs_add_le _ _).trans (by
      rw [abs_one,abs_mul,abs_of_nonneg hτ0]; nlinarith [hB p.2.2,abs_nonneg (b p.2.2)])
    rw [Real.norm_eq_abs,abs_mul,abs_mul,show (1+B)^3=(1+B)*(1+B)*(1+B) by ring]
    exact mul_le_mul (mul_le_mul a1 a2 (abs_nonneg _) (by linarith)) a3 (abs_nonneg _) (by positivity)
  have e : retJ μ (fun k' => 1+τ*b k') k-(μ k).real univ-τ*retJl μ b k=
      ∫ p,((1+τ*b p.1)*(1+τ*b p.2.1)*(1+τ*b p.2.2)-1-τ*(b p.1+b p.2.1+b p.2.2)) ∂μ k := by
    have iA1 : Integrable (fun p : K × K × K => (1+τ*b p.1)*(1+τ*b p.2.1)*(1+τ*b p.2.2)-1) (μ k) :=
      iP.sub (integrable_const _)
    have iτS : Integrable (fun p : K × K × K => τ*(b p.1+b p.2.1+b p.2.2)) (μ k) := iS.const_mul τ
    rw [integral_sub iA1 iτS,integral_sub iP (integrable_const _),integral_const_mul,integral_const]
    simp [retJ,retJl,smul_eq_mul]
  rw [e,← Real.norm_eq_abs]
  have hbd : ∀ p : K × K × K,‖(1+τ*b p.1)*(1+τ*b p.2.1)*(1+τ*b p.2.2)-1-τ*(b p.1+b p.2.1+b p.2.2)‖ ≤
      (3*B^2+B^3)*τ^2 := by
    intro p
    have e2 : (1+τ*b p.1)*(1+τ*b p.2.1)*(1+τ*b p.2.2)-1-τ*(b p.1+b p.2.1+b p.2.2)=
        τ^2*(b p.1*b p.2.1+b p.1*b p.2.2+b p.2.1*b p.2.2)+τ^3*(b p.1*b p.2.1*b p.2.2) := by ring
    rw [e2,Real.norm_eq_abs]
    have q1 := hB p.1; have q2 := hB p.2.1; have q3 := hB p.2.2
    have t1 : |b p.1*b p.2.1+b p.1*b p.2.2+b p.2.1*b p.2.2| ≤ 3*B^2 := by
      have := abs_add_three (b p.1*b p.2.1) (b p.1*b p.2.2) (b p.2.1*b p.2.2)
      rw [abs_mul,abs_mul,abs_mul] at this
      nlinarith [mul_le_mul q1 q2 (abs_nonneg _) hB0,mul_le_mul q1 q3 (abs_nonneg _) hB0,
        mul_le_mul q2 q3 (abs_nonneg _) hB0]
    have t2 : |b p.1*b p.2.1*b p.2.2| ≤ B^3 := by
      rw [abs_mul,abs_mul,show B^3=B*B*B by ring]
      exact mul_le_mul (mul_le_mul q1 q2 (abs_nonneg _) hB0) q3 (abs_nonneg _) (by positivity)
    have hτ3 : τ^3 ≤ τ^2 := by nlinarith [sq_nonneg τ]
    calc |τ^2*(b p.1*b p.2.1+b p.1*b p.2.2+b p.2.1*b p.2.2)+τ^3*(b p.1*b p.2.1*b p.2.2)|
        ≤ τ^2*(3*B^2)+τ^3*B^3 := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ τ^2),abs_of_nonneg (by positivity : (0:ℝ) ≤ τ^3)]
          exact add_le_add (mul_le_mul_of_nonneg_left t1 (by positivity)) (mul_le_mul_of_nonneg_left t2 (by positivity))
      _ ≤ (3*B^2+B^3)*τ^2 := by nlinarith [mul_le_mul_of_nonneg_right hτ3 (by positivity : (0:ℝ) ≤ B^3)]
  calc _ ≤ (3*B^2+B^3)*τ^2*(μ k).real univ := norm_integral_le_of_norm_le_const (ae_of_all _ hbd)
    _=_ := by ring

/-- **le:dir-strict for the kernel `𝒥`.** For a family of finite nonnegative measures `μ_k` with mass
`λ(k)≤λ_+` and the accessibility input (le:dir-access, `J_{g_0}≥c_0` with
`g_0=e^{Dx}ψ(v)+e^{D(1-x)}ψ(-v)`), the weight of le:dir-strict exists. -/
theorem dir_strict_kernel (v : K → ℝ) (hv : Measurable v) {lp bm bp vs Ψ : ℝ} (hbm : 0<bm)
    (hbmp : bm ≤ bp) (hvs : 0<vs) (hlp : ∀ k,(μ k).real univ ≤ lp) (ψ : ℝ → ℝ) (hψm : Measurable ψ)
    (hψ0 : ∀ u,0 ≤ ψ u) (hψs : ∀ u ≤ vs,ψ u=0) (hψb : ∀ u,ψ u ≤ Ψ)
    (hacc : ∀ D : ℝ,∃ c0>0,∀ x,0 ≤ x → x ≤ 1 → ∀ k,
      c0 ≤ retJl μ (fun k => exp (D*x)*ψ (v k)+exp (D*(1-x))*ψ (-v k)) k) :
    ∃ T0>0,∃ ξ0>0,∃ T1 ∈ Ioo 0 T0,∃ a : ℝ → ℝ → K → ℝ,(∀ x k,Continuous fun t => a t x k) ∧
      (∀ x,0 ≤ x → x ≤ 1 → ∀ k,1+ξ0 ≤ a 0 x k) ∧ (∀ x,0 ≤ x → x ≤ 1 → ∀ k,a T0 x k ≤ 1-ξ0) ∧
      ∀ t ∈ Ioo 0 T0,t ≠ T1 → ∀ x,0 ≤ x → x ≤ 1 → ∀ k,∃ dt dx,HasDerivAt (fun s => a s x k) dt t ∧
        HasDerivAt (fun y => a t y k) dx x ∧ ∀ b0 ∈ Icc bm bp,
          -dt+v k*dx+2*b0*(retJ μ (a t x) k-(μ k).real univ*a t x k) ≤ -ξ0 := by
  refine dir_strict_weight v (fun k => (μ k).real univ) hv hbm hbmp hvs
    (fun k => ⟨measureReal_nonneg,hlp k⟩) ψ hψm hψ0 hψs hψb (retJ μ) (retJl μ)
    (funext fun k => retJ_one μ k) (fun c h hh hB k => retJl_const_sub μ c hh hB k)
    (fun h _ _ hh k => retJl_nonneg μ hh k) (fun B => ?_) hacc
  refine ⟨(3*|B|^2+|B|^3)*lp,fun τ hτ0 hτ1 b hb hB k => ?_⟩
  have hB' : ∀ k,|b k| ≤ |B| := fun k => (hB k).trans (le_abs_self B)
  refine (retJ_taylor μ hb (abs_nonneg B) hB' hτ0 hτ1 k).trans ?_
  have := hlp k
  have : 0 ≤ 3*|B|^2+|B|^3 := by positivity
  gcongr

/-- **le:dir-access, the reduction in `x`.** For `x∈[0,1]`, `e^{Dx},e^{D(1-x)}≥\min(1,e^D)`, so
`J_{g^0}\ge\min(1,e^D)J_{ψ(v)+ψ(-v)}`. Hence a positive lower bound of `J_{ψ(v)+ψ(-v)}`, uniform
in `k`, gives the input `hacc` of [dir_strict_kernel] for every `D`. -/
theorem access_of_lower (v : K → ℝ) (hv : Measurable v) (ψ : ℝ → ℝ) (hψm : Measurable ψ)
    (hψ0 : ∀ u,0 ≤ ψ u) {Ψ : ℝ} (hψb : ∀ u,ψ u ≤ Ψ) {c : ℝ} (hc : 0<c)
    (hlow : ∀ k,c ≤ retJl μ (fun k => ψ (v k)+ψ (-v k)) k) :
    ∀ D : ℝ,∃ c0>0,∀ x,0 ≤ x → x ≤ 1 → ∀ k,
      c0 ≤ retJl μ (fun k => exp (D*x)*ψ (v k)+exp (D*(1-x))*ψ (-v k)) k := by
  intro D
  set m := min 1 (exp D)
  have hm : 0<m := lt_min one_pos (exp_pos D)
  refine ⟨m*c,mul_pos hm hc,fun x hx0 hx1 k => ?_⟩
  have hlow1 : ∀ y,0 ≤ y → y ≤ 1 → m ≤ exp (D*y) := by
    intro y hy0 hy1
    rcases le_total 0 D with hD | hD
    · exact (min_le_left _ _).trans (one_le_exp (mul_nonneg hD hy0))
    · exact (min_le_right _ _).trans (exp_le_exp.mpr (by nlinarith))
  have e1 := hlow1 x hx0 hx1
  have e2 := hlow1 (1-x) (by linarith) (by linarith)
  -- `J_{g^0}-mJ_{ψ}=J_{g^0-mψ}≥0`
  set h1 : K → ℝ := fun k => ψ (v k)+ψ (-v k)
  set h2 : K → ℝ := fun k => exp (D*x)*ψ (v k)+exp (D*(1-x))*ψ (-v k)
  have mh1 : Measurable h1 := (hψm.comp hv).add (hψm.comp hv.neg)
  have mh2 : Measurable h2 := (measurable_const.mul (hψm.comp hv)).add (measurable_const.mul (hψm.comp hv.neg))
  have b1 : ∀ k,|h1 k| ≤ 2*Ψ := fun k => by
    rw [abs_of_nonneg (add_nonneg (hψ0 _) (hψ0 _))]; linarith [hψb (v k),hψb (-v k)]
  have b2 : ∀ k,|h2 k| ≤ (exp (|D|)+exp (|D|))*Ψ := fun k => by
    have p1 : exp (D*x) ≤ exp (|D|) := exp_le_exp.mpr (by
      nlinarith [abs_nonneg D,le_abs_self D,neg_abs_le D])
    have p2 : exp (D*(1-x)) ≤ exp (|D|) := exp_le_exp.mpr (by
      nlinarith [abs_nonneg D,le_abs_self D,neg_abs_le D])
    rw [abs_of_nonneg (by have := hψ0 (v k); have := hψ0 (-v k); positivity)]
    nlinarith [hψb (v k),hψb (-v k),hψ0 (v k),hψ0 (-v k),exp_pos (D*x),exp_pos (D*(1-x))]
  have lin : ∀ (h : K → ℝ),Measurable h → (∀ k,|h k| ≤ (exp (|D|)+exp (|D|))*Ψ+2*Ψ) →
      Integrable (fun p : K × K × K => h p.1+h p.2.1+h p.2.2) (μ k) := fun h mh hb =>
    ((integrable_leg μ mh hb k Prod.fst measurable_fst).add
      (integrable_leg μ mh hb k (fun p => p.2.1) (measurable_fst.comp measurable_snd))).add
      (integrable_leg μ mh hb k (fun p => p.2.2) (measurable_snd.comp measurable_snd))
  have hΨ : 0 ≤ Ψ := (hψ0 0).trans (hψb 0)
  have i1 := lin h1 mh1 fun k => (b1 k).trans (by have := exp_pos (|D|); nlinarith)
  have i2 := lin h2 mh2 fun k => (b2 k).trans (by linarith)
  have key : m*retJl μ h1 k ≤ retJl μ h2 k := by
    simp only [retJl]
    rw [← integral_const_mul]
    refine integral_mono (i1.const_mul m) i2 fun p => ?_
    have q : ∀ y,m*(ψ (v y)+ψ (-v y)) ≤ exp (D*x)*ψ (v y)+exp (D*(1-x))*ψ (-v y) := fun y => by
      nlinarith [hψ0 (v y),hψ0 (-v y)]
    simp only [h1,h2]
    nlinarith [q p.1,q p.2.1,q p.2.2]
  calc m*c ≤ m*retJl μ h1 k := mul_le_mul_of_nonneg_left (hlow k) hm.le
    _ ≤ _ := key

/-- **The compactness step of le:dir-access**: a continuous function on a compact space that is
positive at every point has a positive lower bound. -/
theorem access_compact {X : Type*} [TopologicalSpace X] [CompactSpace X] [Nonempty X] {F : X → ℝ}
    (hF : Continuous F) (hpos : ∀ k,0<F k) : ∃ c>0,∀ k,c ≤ F k := by
  obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMinOn univ_nonempty hF.continuousOn
  exact ⟨F x,hpos x,fun k => hx (mem_univ k)⟩

end
end SlabHeat3D
