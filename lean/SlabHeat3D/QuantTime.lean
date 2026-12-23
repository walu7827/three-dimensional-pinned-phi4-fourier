import SlabHeat3D.QuantContour
import SlabHeat3D.HartreeTimeReconstruction

/-!
# Quantitative Hartree time reconstruction (time window explicit)
-/

namespace SlabHeat3D
open Complex MeasureTheory
noncomputable section

/-- `x(1+B)≤e^{(|log x|+1)(1+B)}`. -/
theorem lin_exp_bound {x B : ℝ} (hx : 0<x) (hB : 0 ≤ B) :
    x*(1+B) ≤ Real.exp ((abs (Real.log x)+1)*(1+B)) := by
  have h1 : x ≤ Real.exp (abs (Real.log x)*(1+B)) := by
    calc x=Real.exp (Real.log x) := (Real.exp_log hx).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by have := le_abs_self (Real.log x); nlinarith [abs_nonneg (Real.log x)])
  have h2 : 1+B ≤ Real.exp (1+B) := by have := Real.add_one_le_exp (1+B); linarith
  calc x*(1+B) ≤ Real.exp (abs (Real.log x)*(1+B))*Real.exp (1+B) :=
        mul_le_mul h1 h2 (by linarith) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; ring_nf

/-- `e^{at}+e^{bt}≤e^{(max(a,b)+1)t}` for `t≥1`. -/
theorem exp_sum_bound {a b t : ℝ} (ht : 1 ≤ t) :
    Real.exp (a*t)+Real.exp (b*t) ≤ Real.exp ((max a b+1)*t) := by
  have ha : Real.exp (a*t) ≤ Real.exp (max a b*t) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))
  have hb : Real.exp (b*t) ≤ Real.exp (max a b*t) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith))
  have h2 : (2:ℝ) ≤ Real.exp t := by have := Real.add_one_le_exp t; linarith
  have e : Real.exp ((max a b+1)*t)=Real.exp (max a b*t)*Real.exp t := by rw [← Real.exp_add]; ring_nf
  rw [e]; nlinarith [Real.exp_pos (max a b*t)]

/-- `cut_ballistic_exponential` with its constant `(1+10B/α)e^{4α/5}`. -/
theorem cut_ballistic_exponential_q {α B : ℝ} (ha : 0<α) (hb : 0≤B) :
    ∃ D : ℝ,0<D ∧ D ≤ (1+10/α)*Real.exp (4*α/5)*(1+B) ∧ ∀ (n : ℕ) (t : ℝ),0≤t → t≤B*n →
    (1+t)*Real.exp (-α*(↑(n/5):ℝ))≤D*Real.exp (-(α/10)*(n:ℝ)) := by
  let L := 1+10*B/α
  have lp : 0<L := by dsimp only [L]; positivity
  refine ⟨L*Real.exp (4*α/5),mul_pos lp (Real.exp_pos _),?_,?_⟩
  · have : L ≤ (1+10/α)*(1+B) := by
      dsimp only [L]
      have : 10*B/α ≤ 10/α*(1+B) := by rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right (by nlinarith) ha.le
      nlinarith [div_nonneg (by norm_num : (0:ℝ) ≤ 10) ha.le]
    have := mul_le_mul_of_nonneg_right this (Real.exp_pos (4*α/5)).le
    linarith
  intro n t _ ht
  have nn := Nat.cast_nonneg (α:=ℝ) n
  have frac : (10*B/α)*α=10*B := div_mul_cancel₀ _ ha.ne'
  have lin : 1+t≤L*(1+α*(n:ℝ)/10) := by
    dsimp only [L]
    nlinarith only [ht,congrArg (·*(n:ℝ)) frac,mul_nonneg ha.le nn,div_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤10) hb) ha.le]
  have d : (n:ℝ)≤5*(↑(n/5):ℝ)+4 := by exact_mod_cast (show n≤5*(n/5)+4 by omega)
  have expb : α*(n:ℝ)/10+-α*(↑(n/5):ℝ)≤4*α/5+ -(α/10)*(n:ℝ) := by
    nlinarith only [mul_le_mul_of_nonneg_left d ha.le]
  calc
    _ ≤ (L*Real.exp (α*(n:ℝ)/10))*Real.exp (-α*(↑(n/5):ℝ)) := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      exact lin.trans (mul_le_mul_of_nonneg_left (by simpa only [add_comm] using Real.add_one_le_exp (α*(n:ℝ)/10)) lp.le)
    _ = L*Real.exp (α*(n:ℝ)/10+-α*(↑(n/5):ℝ)) := by rw [Real.exp_add,mul_assoc]
    _ ≤ L*Real.exp (4*α/5+ -(α/10)*(n:ℝ)) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr expb) lp.le
    _ = _ := by rw [Real.exp_add,mul_assoc]

theorem physical_hartree_time_reconstruction_on_narrow_lines_q {ν : ℝ} (hν : 0<ν) :
    ∃ σ : ℝ,0<σ ∧ ∀ η : ℝ,0<η → η≤σ →
    ∃ E c c0 : ℝ,0<E ∧ 3*E<ν^4 ∧ 0<c ∧ 0 ≤ c0 ∧ ∃ N : ℕ,∀ B : ℝ,0 ≤ B →
    ∃ D : ℝ,0<D ∧ D ≤ Real.exp (c0*(1+B)) ∧ ∃ J : ℕ,0<J ∧ (J:ℝ) ≤ c0*(1+B) ∧
    ∀ (n M : ℕ) [NeZero M],N≤n → ∀ (ε : ℝ) (hε : 0≤ε) (_ : ε≤E) (hs : 3*ε<ν^4)
      (i j : Site n M) (t : ℝ),0≤t → t≤B*n →
      let hg : (0:ℝ)≤1 := by norm_num
      let U := hartreeEnergyRoot n M hν hg hε hs
      ‖(positionReading U U⁻¹ t i j:ℂ)-finiteRightReading hν hε hs i j J η t‖≤D*Real.exp (-c*(n:ℝ)) := by
  obtain ⟨σ,sp,choose⟩ := physical_right_line_truncation_on_narrow_lines_q hν
  refine ⟨σ,sp,?_⟩
  intro η ep inside
  obtain ⟨E,c0,Ep,sm,hc0,N,chooseB⟩ := choose η ep inside
  have hg : (0:ℝ)≤1 := by norm_num
  obtain ⟨α,ap,A,hA,cut⟩ := physical_cutoff_dynamics hν hg sm
  let c := min 1 (α/10)
  let P := 1/ν^4+1/ν^3
  have pp : 0<P := by dsimp only [P]; positivity
  have cp : 0<c := lt_min zero_lt_one (by positivity)
  set x := (A+1)*E*P*((1+10/α)*Real.exp (4*α/5))
  have hx : 0<x := by positivity
  set a := abs (Real.log x)+1
  refine ⟨E,c,max a c0+1,Ep,sm,cp,by positivity,N,fun B hb => ?_⟩
  obtain ⟨K,kp,hK,J,jp,hJ,right⟩ := chooseB B hb
  obtain ⟨L,lp,hLB,win⟩ := cut_ballistic_exponential_q ap hb
  let D := A*E*P*L+K
  have Dp : 0<D := by dsimp only [D]; positivity
  have hD : D ≤ Real.exp ((max a c0+1)*(1+B)) := by
    have h1 : A*E*P*L ≤ x*(1+B) := by
      have : A*E*P*L ≤ A*E*P*((1+10/α)*Real.exp (4*α/5)*(1+B)) :=
        mul_le_mul_of_nonneg_left hLB (by positivity)
      have h5 : A*E*P*((1+10/α)*Real.exp (4*α/5)*(1+B)) ≤ (A+1)*E*P*((1+10/α)*Real.exp (4*α/5)*(1+B)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) Ep.le) pp.le)
          (by positivity)
      simp only [x]; nlinarith
    have h2 := lin_exp_bound hx hb
    have h3 := exp_sum_bound (a:=a) (b:=c0) (t:=1+B) (by linarith)
    simp only [D]
    linarith [hK]
  refine ⟨D,Dp,hD,J,jp,hJ.trans (by nlinarith [le_max_right a c0]),?_⟩
  intro n M inst hn ε hε he hs i j t ht htime _ U
  let X := positionReading U U⁻¹ t i j
  let Y := cutoffPositionReading n M hν hg hε hs (n/5) t i j
  let F := finiteRightReading hν hε hs i j J η t
  have cut' : |X-Y|≤A*ε*Real.exp (-α*(↑(n/5):ℝ))*(1/ν^4+t/ν^3) := cut n M ε hε he _ t ht i j
  have time' : 1/ν^4+t/ν^3≤P*(1+t) := by
    dsimp only [P]; have p : 0≤t*(1/ν^4) := by positivity
    linarith only [p,show 0≤1/ν^3 by positivity,show (1/ν^4+1/ν^3)*(1+t)=1/ν^4+t/ν^3+t*(1/ν^4)+1/ν^3 by ring]
  have conv : |X-Y|≤(A*E*P*L)*Real.exp (-c*(n:ℝ)) := by
    calc
      _ ≤ _ := cut'
      _ ≤ (A*E*Real.exp (-α*(↑(n/5):ℝ)))*(P*(1+t)) := by gcongr
      _ = A*E*P*((1+t)*Real.exp (-α*(↑(n/5):ℝ))) := by ring
      _ ≤ A*E*P*(L*Real.exp (-(α/10)*(n:ℝ))) := mul_le_mul_of_nonneg_left (win n t ht htime) (by positivity)
      _ ≤ _ := by rw [←mul_assoc]; apply mul_le_mul_of_nonneg_left _ (by positivity); apply Real.exp_le_exp.mpr; gcongr; exact min_le_right _ _
  have r : ‖(Y:ℂ)-F‖≤K*Real.exp (-(n:ℝ)) := (right n M hn ε hε he hs i j t ht htime).2
  have r' : ‖(Y:ℂ)-F‖≤K*Real.exp (-c*(n:ℝ)) := r.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_right (min_le_left 1 (α/10)) (Nat.cast_nonneg (α:=ℝ) n)])) kp.le)
  change ‖(X:ℂ)-F‖≤_
  have tr := norm_sub_le_norm_sub_add_norm_sub (X:ℂ) (Y:ℂ) F
  rw [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at tr
  exact tr.trans ((add_le_add conv r').trans_eq (by dsimp only [D]; ring))

end
end SlabHeat3D
