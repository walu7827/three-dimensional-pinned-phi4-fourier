import SlabHeat3D.QuantJoint
import SlabHeat3D.PathAngles

/-! # Quantitative weighted circle and path errors (time window explicit)

`ballistic_weighted_error` with its constant `L²(D+K)`, `L≤(1+2/η+2/c)(1+B)`; the weighted
errors then have constants `≤e^{c_1(1+B)}`. -/

namespace SlabHeat3D
open Complex Filter MeasureTheory Set Finset
open scoped Topology Interval
noncomputable section

theorem ballistic_weighted_error_q {B η c D K : ℝ} (hb : 0≤B) (ep : 0<η) (cp : 0<c)
    (dp : 0<D) (kp : 0<K) :
    ∃ C : ℝ,0<C ∧ C ≤ (1+2/η+2/c)^2*(1+B)^2*(D+K) ∧ ∀ (n : ℕ) (t : ℝ) (z : ℂ),0≤t → t≤B*n →
    ‖z‖≤D*Real.exp (-c*(n:ℝ))+K*Real.exp (-η*t) → (1+t)^((7:ℝ)/6)*‖z‖≤C := by
  let a := min η (c/(1+B))
  have ap : 0<a := lt_min ep (by positivity)
  let L := 1+2/a
  have lp : 0<L := by dsimp only [L]; positivity
  have hL : L ≤ (1+2/η+2/c)*(1+B) := by
    have h1 : 2/a ≤ 2/η+2/c*(1+B) := by
      rcases le_total η (c/(1+B)) with h|h
      · have : a=η := min_eq_left h
        rw [this]; have : 0 ≤ 2/c*(1+B) := by positivity
        linarith
      · have : a=c/(1+B) := min_eq_right h
        rw [this,div_div_eq_mul_div,mul_comm,mul_div_assoc,mul_comm]
        have : 0 ≤ 2/η := by positivity
        linarith
    dsimp only [L]
    have : 0 ≤ 2/η*B := by positivity
    nlinarith [div_pos (two_pos) cp]
  refine ⟨L^2*(D+K),by positivity,?_,?_⟩
  · have := pow_le_pow_left₀ lp.le hL 2
    rw [mul_pow] at this
    exact mul_le_mul_of_nonneg_right this (by positivity)
  intro n t z ht hw err
  have ac : a*(1+B)≤c := (le_div_iff₀ (by positivity : 0<1+B)).mp (min_le_right ..)
  have cn : a*t≤c*n := calc
    _ ≤ a*((1+B)*n) := mul_le_mul_of_nonneg_left (hw.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))) ap.le
    _ ≤ c*n := by rw [←mul_assoc]; exact mul_le_mul_of_nonneg_right ac (by positivity)
  have et : a*t≤η*t := mul_le_mul_of_nonneg_right (min_le_left ..) ht
  have e := err.trans (add_le_add
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [cn] : -c*n≤ -(a*t))) dp.le)
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [et] : -η*t≤ -(a*t))) kp.le))
  have lin : 1+t≤L*Real.exp (a*t/2) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp (a*t/2)) lp.le)
    dsimp only [L]
    field_simp
    nlinarith only [ap,ht,mul_nonneg (sq_nonneg a) ht]
  have w : (1+t)^((7:ℝ)/6)≤L^2*Real.exp (a*t) := calc
    _ ≤ (1+t)^((2:ℕ):ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    _ ≤ (L*Real.exp (a*t/2))^2 := by rw [Real.rpow_natCast]; exact pow_le_pow_left₀ (by positivity) lin 2
    _ = _ := by rw [mul_pow,sq (Real.exp _),←Real.exp_add,add_halves]
  apply (mul_le_mul w e (norm_nonneg _) (by positivity)).trans
  rw [←add_mul,Real.exp_neg]
  exact le_of_eq (by field_simp)

/-- In the precise weight of (26), the uncut physical readout differs
by a bounded amount from the finite transverse synthesis of (34).
The size-uniform estimate for that angular main term remains separate. -/
theorem weighted_hartree_circle_error_q {ν : ℝ} (hν : 0<ν) :
    ∃ E c1 : ℝ,0<E ∧ 3*E<ν^4 ∧ 0 ≤ c1 ∧ ∃ N : ℕ,∀ B : ℝ,0 ≤ B →
    ∃ C : ℝ,0<C ∧ C ≤ Real.exp (c1*(1+B)) ∧ ∃ J : ℕ,0<J ∧ (J:ℝ) ≤ c1*(1+B) ∧
    ∀ (n M : ℕ) [NeZero M],N≤n → ∀ (ε : ℝ) (hε : 0≤ε) (_ : ε≤E) (hs : 3*ε<ν^4)
      (i j : Site n M) (t : ℝ),0≤t → t≤B*n →
    let hg : (0:ℝ)≤1 := by norm_num
    let U := hartreeEnergyRoot n M hν hg hε hs
    (1+t)^((7:ℝ)/6)*‖(positionReading U U⁻¹ t i j:ℂ)-siteCircleReading hν hε hs i j J t‖≤C := by
  obtain ⟨η,E,c,K,c0,ep,Ep,sm,cp,kp,hc0,N,chooseB⟩ := physical_hartree_circle_reconstruction_q hν
  set x := (1+2/η+2/c)^2
  have hx : 0<x := by positivity
  set c1 := 2+(abs (Real.log x)+1)+(max c0 (abs (Real.log K)+1)+1)
  have hc1 : 0 ≤ c1 := by positivity
  refine ⟨E,c1,Ep,sm,hc1,N,fun B hb => ?_⟩
  obtain ⟨D,dp,hD,J,jp,hJ,h⟩ := chooseB B hb
  obtain ⟨C,p,hC,b⟩ := ballistic_weighted_error_q hb ep cp dp kp
  have hB1 : (1:ℝ) ≤ 1+B := by linarith
  have e1 : (1+B)^2 ≤ Real.exp (2*(1+B)) := by
    have h0 : 1+B ≤ Real.exp (1+B) := by have := Real.add_one_le_exp (1+B); linarith
    calc (1+B)^2 ≤ Real.exp (1+B)^2 := pow_le_pow_left₀ (by linarith) h0 2
      _ = _ := by rw [← Real.exp_nat_mul]; ring_nf
  have e2 : x ≤ Real.exp ((abs (Real.log x)+1)*(1+B)) := by
    have := lin_exp_bound hx hb; nlinarith
  have e3 : K ≤ Real.exp ((abs (Real.log K)+1)*(1+B)) := by
    have := lin_exp_bound kp hb; nlinarith
  have e4 : D+K ≤ Real.exp ((max c0 (abs (Real.log K)+1)+1)*(1+B)) :=
    (add_le_add hD e3).trans (exp_sum_bound hB1)
  have hCb : C ≤ Real.exp (c1*(1+B)) := by
    refine hC.trans ?_
    have hm := mul_le_mul (mul_le_mul e2 e1 (by positivity) (Real.exp_pos _).le) e4 (by positivity) (by positivity)
    refine hm.trans (le_of_eq ?_)
    rw [← Real.exp_add,← Real.exp_add]; simp only [c1]; ring_nf
  refine ⟨C,p,hCb,J,jp,hJ.trans (mul_le_mul_of_nonneg_right (by
    simp only [c1]; have := le_max_left c0 (abs (Real.log K)+1); have := abs_nonneg (Real.log x); linarith) (by linarith)),?_⟩
  intro n M inst hn ε hε he hs i j t ht hw hg U
  exact b n t _ ht hw (h n M hn ε hε he hs i j t ht hw).2

theorem weighted_hartree_path_error_q {ν : ℝ} (hν : 0<ν) :
    ∃ E c1 : ℝ,0<E ∧ 3*E<ν^4 ∧ 0 ≤ c1 ∧ ∃ N : ℕ,∀ B : ℝ,0 ≤ B →
    ∃ C : ℝ,0<C ∧ C ≤ Real.exp (c1*(1+B)) ∧ ∃ J : ℕ,0<J ∧ (J:ℝ) ≤ c1*(1+B) ∧
    ∀ (n M : ℕ) [NeZero M],N≤n → ∀ (ε : ℝ) (hε : 0≤ε) (_ : ε≤E) (hs : 3*ε<ν^4)
      (i j : Site n M) (t : ℝ),0≤t → t≤B*n →
    let hg : (0:ℝ)≤1 := by norm_num
    let U := hartreeEnergyRoot n M hν hg hε hs
    (1+t)^((7:ℝ)/6)*‖(positionReading U U⁻¹ t i j:ℂ)-sitePathReading hν hε hs i j J t‖≤C := by
  obtain ⟨E,c1,ep,sm,hc1,N,chooseB⟩ := weighted_hartree_circle_error_q hν
  refine ⟨E,c1,ep,sm,hc1,N,fun B hb => ?_⟩
  obtain ⟨C,cp,hC,J,jp,hJ,h⟩ := chooseB B hb
  refine ⟨C,cp,hC,J,jp,hJ,?_⟩
  intro n M inst hn ε hε he hs i j t ht hw hg U
  rw [←site_path_identity]
  exact h n M hn ε hε he hs i j t ht hw

end
end SlabHeat3D
