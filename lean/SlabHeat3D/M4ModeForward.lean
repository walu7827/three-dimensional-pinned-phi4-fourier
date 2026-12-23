import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# M4: the forward recursion of one transverse mode (le:dir-face, third line, near resonance)

directional.tex, proof of le:dir-face: "If `|a_⊥+3ε c̄-ξ²|≤2+δ`, recur from each face to the middle;
the `h`-th power of the bare recursion matrix is at most `C(1+h)e^{C√δh}≤C_κe^{κh/2}` for `δ` small,
and a discrete Gronwall argument with the summable `v_l` bounds the `D_κ`-weighted norm by the face
momenta and the full right-hand side."

The bare recursion `p_{l+1}=λp_l-p_{l-1}` with `λ=ρ+ρ'`, `ρρ'=1`: `q_l=p_{l+1}-ρ'p_l` satisfies
`q_l=ρq_{l-1}`, so with `|ρ|,|ρ'|≤R` the propagator grows at most like `(1+h)R^h`.
-/

namespace SlabHeat3D
open Finset

noncomputable section

/-- **The `q`-recursion.** If `p_{l+2}=(ρ+ρ')p_{l+1}-p_l+h` and `ρρ'=1`, then `q=p_{l+2}-ρ'p_{l+1}`
satisfies `q=ρ(p_{l+1}-ρ'p_l)+h`. -/
theorem q_step {ρ ρ' : ℂ} (hρ : ρ*ρ'=1) {a b c h : ℂ} (hrec : c=(ρ+ρ')*b-a+h) :
    c-ρ'*b=ρ*(b-ρ'*a)+h := by
  rw [hrec]; linear_combination a*hρ

/-- **Forward growth near resonance.** Let `λ=ρ+ρ'`, `ρρ'=1`, `|ρ|,|ρ'|≤e^a` (`a>0`, `c=1-e^{-a}`),
and `|p_{l+2}-λp_{l+1}+p_l|≤η|p_{l+1}|+G` for `l+2≤N`, with `η≤c²/2`. Then
`|p_l|≤Xe^{2al}` for `l≤N`, `X=|p_0|+(2/c)(|p_1-ρ'p_0|+G/c)`. -/
theorem mode_forward {ρ ρ' : ℂ} {a η G : ℝ} (ha : 0<a) (hρρ : ρ*ρ'=1) (hρ : ‖ρ‖ ≤ Real.exp a)
    (hρ' : ‖ρ'‖ ≤ Real.exp a) (hη0 : 0 ≤ η) (hη : η ≤ (1-Real.exp (-a))^2/2) (hG : 0 ≤ G)
    (p : ℕ → ℂ) (N : ℕ) (hrec : ∀ l,l+2 ≤ N → ‖p (l+2)-(ρ+ρ')*p (l+1)+p l‖ ≤ η*‖p (l+1)‖+G) :
    ∀ l ≤ N,‖p l‖ ≤ (‖p 0‖+2/(1-Real.exp (-a))*(‖p 1-ρ'*p 0‖+G/(1-Real.exp (-a))))*Real.exp (2*a*l) := by
  set c := 1-Real.exp (-a) with hcdef
  have hc : 0<c := by have := Real.exp_lt_one_iff.mpr (by linarith : -a<0); linarith
  have hc1 : c ≤ 1 := by have := Real.exp_pos (-a); linarith
  set X := ‖p 0‖+2/c*(‖p 1-ρ'*p 0‖+G/c)
  set Y := ‖p 1-ρ'*p 0‖+(η*X+G)/c
  set θ := Real.exp (2*a)
  have hea : Real.exp a*Real.exp (-a)=1 := by rw [← Real.exp_add]; simp
  have hθ : θ=Real.exp a*Real.exp a := by simp only [θ]; rw [← Real.exp_add,two_mul]
  have hX0 : 0 ≤ X := by positivity
  have hY0 : 0 ≤ Y := by positivity
  -- the two closure conditions
  have cY : Real.exp (-a)*Y+η*X+G ≤ Y := by
    have : Y*c=‖p 1-ρ'*p 0‖*c+(η*X+G) := by simp only [Y]; field_simp
    have hq := norm_nonneg (p 1-ρ'*p 0)
    nlinarith [Real.exp_pos (-a)]
  have cX : Real.exp (-a)*X+Real.exp (-a)*Real.exp (-a)*Y ≤ X := by
    have hY : Y ≤ X*c/2+‖p 1-ρ'*p 0‖*(1-1)+(‖p 1-ρ'*p 0‖+G/c) := by
      have h1 : η*X/c ≤ X*c/2 := by rw [div_le_iff₀ hc]; nlinarith
      simp only [Y]; rw [add_div]; nlinarith
    have hXc : X*c/2 ≥ ‖p 1-ρ'*p 0‖+G/c := by
      simp only [X]
      have : 2/c*(‖p 1-ρ'*p 0‖+G/c)*c/2=‖p 1-ρ'*p 0‖+G/c := by field_simp
      nlinarith [norm_nonneg (p 0)]
    have he : Real.exp (-a)*Real.exp (-a) ≤ 1 := by
      have := Real.exp_pos (-a); nlinarith
    have : Real.exp (-a)*Real.exp (-a)*Y ≤ Y := by nlinarith
    nlinarith
  -- joint induction
  have key : ∀ l ≤ N,‖p l‖ ≤ X*θ^l ∧ (l+1 ≤ N → ‖p (l+1)-ρ'*p l‖ ≤ Y*θ^l) := by
    intro l
    induction l with
    | zero =>
      intro _; simp only [pow_zero,mul_one]
      refine ⟨?_,fun _ => ?_⟩
      · simp only [X]; have : 0 ≤ 2/c*(‖p 1-ρ'*p 0‖+G/c) := by positivity
        linarith
      · simp only [Y]; have : 0 ≤ (η*X+G)/c := by positivity
        linarith
    | succ l ih =>
      intro hl
      obtain ⟨hP,hQ⟩ := ih (by omega)
      have hQ' := hQ hl
      have hθl : 1 ≤ θ^l := one_le_pow₀ (Real.one_le_exp (by linarith))
      have hθp : 0<θ := Real.exp_pos _
      -- `P_{l+1}≤e^aP_l+Q_l`
      have hP1 : ‖p (l+1)‖ ≤ X*θ^(l+1) := by
        have e : p (l+1)=ρ'*p l+(p (l+1)-ρ'*p l) := by ring
        have : ‖p (l+1)‖ ≤ Real.exp a*(X*θ^l)+Y*θ^l := by
          rw [e]
          refine (norm_add_le _ _).trans (add_le_add ?_ hQ')
          rw [norm_mul]; exact mul_le_mul hρ' hP (norm_nonneg _) (Real.exp_pos _).le
        refine this.trans ?_
        have e3 : Real.exp a*(X*θ^l)+Y*θ^l=θ^(l+1)*(Real.exp (-a)*X+Real.exp (-a)*Real.exp (-a)*Y) := by
          rw [pow_succ]
          linear_combination (-θ^l*Real.exp (-a)*(X+Real.exp (-a)*Y))*hθ+
            (-θ^l*(Real.exp a*X+Y*(Real.exp a*Real.exp (-a)+1)))*hea
        rw [e3,mul_comm (X) _]
        exact mul_le_mul_of_nonneg_left cX (by positivity)
      refine ⟨hP1,fun hl2 => ?_⟩
      -- `Q_{l+1}≤e^aQ_l+ηP_{l+1}+G`
      have hr := hrec l hl2
      set h := p (l+2)-(ρ+ρ')*p (l+1)+p l
      have hq := q_step hρρ (a:=p l) (b:=p (l+1)) (c:=p (l+2)) (h:=h) (by simp only [h]; ring)
      rw [show l+1+1=l+2 by ring,hq]
      have hθ1 : 1 ≤ θ^(l+1) := one_le_pow₀ (Real.one_le_exp (by linarith))
      calc ‖ρ*(p (l+1)-ρ'*p l)+h‖ ≤ Real.exp a*(Y*θ^l)+(η*(X*θ^(l+1))+G) := by
            refine (norm_add_le _ _).trans (add_le_add ?_ (hr.trans ?_))
            · rw [norm_mul]; exact mul_le_mul hρ hQ' (norm_nonneg _) (Real.exp_pos _).le
            · exact add_le_add (mul_le_mul_of_nonneg_left hP1 hη0) le_rfl
        _ ≤ θ^(l+1)*(Real.exp (-a)*Y+η*X+G) := by
            have e4 : Real.exp a*(Y*θ^l)=θ^(l+1)*(Real.exp (-a)*Y) := by
              rw [pow_succ]
              linear_combination (-θ^l*Real.exp (-a)*Y)*hθ+(-θ^l*Y*Real.exp a)*hea
            rw [e4]
            have : G ≤ θ^(l+1)*G := le_mul_of_one_le_left hG hθ1
            nlinarith
        _ ≤ Y*θ^(l+1) := by rw [mul_comm Y]; exact mul_le_mul_of_nonneg_left cY (by positivity)
  intro l hl
  have e : Real.exp (2*a*l)=θ^l := by simp only [θ]; rw [← Real.exp_nat_mul]; ring_nf
  rw [e]; exact (key l hl).1

end
end SlabHeat3D

namespace SlabHeat3D
open Finset
noncomputable section

/-- The roots of `ρ²-λρ+1`. -/
theorem roots_exist (lam : ℂ) : ∃ ρ ρ' : ℂ,ρ*ρ'=1 ∧ ρ+ρ'=lam ∧ 1 ≤ ‖ρ‖ := by
  obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq (lam^2-4) two_pos
  set r1 := (lam+s)/2; set r2 := (lam-s)/2
  have hp : r1*r2=1 := by simp only [r1,r2]; linear_combination (-1/4:ℂ)*hs
  have hsum : r1+r2=lam := by simp only [r1,r2]; ring
  by_cases h : 1 ≤ ‖r1‖
  · exact ⟨r1,r2,hp,hsum,h⟩
  · refine ⟨r2,r1,by rw [mul_comm]; exact hp,by rw [add_comm]; exact hsum,?_⟩
    replace h := not_le.mp h
    have : ‖r1‖*‖r2‖=1 := by rw [← norm_mul,hp,norm_one]
    nlinarith [norm_nonneg r1,norm_nonneg r2]

/-- The polynomial inequality: `(cy-x)²+(1-c²)(y²-4)≥(y-2)²` for `|x|≤2`, `|c|≤1`, `y≥2`. -/
theorem seg_ineq {x c y : ℝ} (hx : |x| ≤ 2) (hc : |c| ≤ 1) (hy : 2 ≤ y) :
    (y-2)^2 ≤ (c*y-x)^2+(1-c^2)*(y^2-4) := by
  have hcx : |c*x| ≤ 2 := by rw [abs_mul]; nlinarith [abs_nonneg c,abs_nonneg x]
  have h4 : 0 ≤ 4-2*(c*x) := by have := le_abs_self (c*x); linarith
  nlinarith [mul_nonneg (by linarith : 0 ≤ y-2) h4,sq_nonneg (x-2*c)]

/-- **The hyperbolic side.** If `ρρ'=1`, `ρ+ρ'=λ`, `|ρ|>e^a` (`a≥0`), then `|λ-x|≥2cosh a-2` for
every `x∈[-2,2]`. -/
theorem seg_dist {ρ ρ' : ℂ} {a : ℝ} (ha : 0 ≤ a) (hρρ : ρ*ρ'=1) (hρ : Real.exp a<‖ρ‖) {x : ℝ}
    (hx : |x| ≤ 2) : 2*Real.cosh a-2 ≤ ‖ρ+ρ'-x‖ := by
  set r := ‖ρ‖
  have hr1 : 1 ≤ r := (Real.one_le_exp ha).trans hρ.le
  have hr0 : 0<r := by linarith
  have hρ0 : ρ ≠ 0 := left_ne_zero_of_mul_eq_one hρρ
  have hρ' : ρ'=ρ⁻¹ := eq_inv_of_mul_eq_one_right hρρ
  set y := r+1/r
  have hy : 2*Real.cosh a ≤ y := by
    rw [Real.cosh_eq]
    have hea : Real.exp a*Real.exp (-a)=1 := by rw [← Real.exp_add]; simp
    have he : 0<Real.exp a := Real.exp_pos a
    have h1 : 1/r ≤ Real.exp (-a) := by
      rw [div_le_iff₀ hr0]; nlinarith [Real.exp_pos (-a)]
    -- `t↦t+1/t` is increasing on `[1,∞)`
    have : Real.exp a+Real.exp (-a) ≤ r+1/r := by
      have hinv : r*(1/r)=1 := by field_simp
      have ht1 : 1/r ≤ 1 := by rw [div_le_one hr0]; exact hr1
      have hF1 : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have hrE : 0 ≤ r-Real.exp a := by linarith
      have h1t : 0 ≤ 1-1/r*Real.exp (-a) := by
        have := mul_le_one₀ ht1 (Real.exp_pos (-a)).le hF1; linarith
      have key : r+1/r-Real.exp a-Real.exp (-a)=(r-Real.exp a)*(1-1/r*Real.exp (-a)) := by
        linear_combination (-(1/r))*hea+(Real.exp (-a))*hinv
      nlinarith [mul_nonneg hrE h1t]
    linarith
  -- coordinates: `Re λ=c·y`, `(Im λ)²=(1-c²)(y²-4)`
  set u := ρ.re; set v := ρ.im
  have hr2 : r^2=u^2+v^2 := by
    simp only [r,u,v]; rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]; ring
  have hre : (ρ+ρ'-x).re=(u/r)*y-x := by
    rw [hρ',Complex.sub_re,Complex.add_re,Complex.inv_re,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
    simp only [y]; field_simp; ring
  have him : (ρ+ρ'-x).im=(v/r)*(r-1/r) := by
    rw [hρ',Complex.sub_im,Complex.add_im,Complex.inv_im,Complex.ofReal_im,Complex.normSq_eq_norm_sq]
    field_simp; ring
  have hc : |u/r| ≤ 1 := by
    rw [abs_div,abs_of_pos hr0,div_le_one hr0]
    have : u^2 ≤ r^2 := by nlinarith [sq_nonneg v]
    exact abs_le_of_sq_le_sq' this hr0.le |>.2 |> fun h => by
      rw [abs_le]; constructor <;> nlinarith [sq_abs u, abs_nonneg u]
  have hv2 : (v/r)^2=1-(u/r)^2 := by field_simp; linarith
  have hy2 : (r-1/r)^2=y^2-4 := by simp only [y]; field_simp; ring
  have hy2' : 2 ≤ y := by
    have := Real.cosh_pos a; have := Real.one_le_cosh a; linarith
  have hsq : (y-2)^2 ≤ ‖ρ+ρ'-x‖^2 := by
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,hre,him]
    have := seg_ineq hx hc hy2'
    nlinarith [hv2,hy2]
  have hcosh : 2*Real.cosh a-2 ≤ y-2 := by linarith
  have h0 : 0 ≤ 2*Real.cosh a-2 := by have := Real.one_le_cosh a; linarith
  calc 2*Real.cosh a-2 ≤ y-2 := hcosh
    _ ≤ ‖ρ+ρ'-x‖ := by
        have hy0 : 0 ≤ y-2 := by linarith
        nlinarith [norm_nonneg (ρ+ρ'-x)]

end
end SlabHeat3D
