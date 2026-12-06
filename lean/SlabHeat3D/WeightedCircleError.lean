import SlabHeat3D.HartreeCircleReading
namespace SlabHeat3D
open Complex Filter MeasureTheory Set
open scoped Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false

theorem ballistic_weighted_error {B η c D K : ℝ} (hb : 0≤B) (ep : 0<η) (cp : 0<c)
    (dp : 0<D) (kp : 0<K) :
    ∃ C : ℝ,0<C ∧ ∀ (n : ℕ) (t : ℝ) (z : ℂ),0≤t → t≤B*n →
    ‖z‖≤D*Real.exp (-c*(n:ℝ))+K*Real.exp (-η*t) → (1+t)^((7:ℝ)/6)*‖z‖≤C := by
  let a := min η (c/(1+B))
  have ap : 0<a := lt_min ep (by positivity)
  let L := 1+2/a
  have lp : 0<L := by dsimp only [L]; positivity
  refine ⟨L^2*(D+K),by positivity,?_⟩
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
theorem weighted_hartree_circle_error {ν B : ℝ} (hν : 0<ν) (hb : 0≤B) :
    ∃ E C : ℝ,0<E ∧ 3*E<ν^4 ∧ 0<C ∧ ∃ J N : ℕ,0<J ∧
    ∀ (n M : ℕ) [NeZero M],N≤n → ∀ (ε : ℝ) (hε : 0≤ε) (_ : ε≤E) (hs : 3*ε<ν^4)
      (i j : Site n M) (t : ℝ),0≤t → t≤B*n →
    let hg : (0:ℝ)≤1 := by norm_num
    let U := hartreeEnergyRoot n M hν hg hε hs
    (1+t)^((7:ℝ)/6)*‖(positionReading U U⁻¹ t i j:ℂ)-siteCircleReading hν hε hs i j J t‖≤C := by
  obtain ⟨η,E,c,D,K,ep,Ep,sm,cp,dp,kp,J,N,jp,h⟩ := physical_hartree_circle_reconstruction hν hb
  obtain ⟨C,p,b⟩ := ballistic_weighted_error hb ep cp dp kp
  refine ⟨E,C,Ep,sm,p,J,N,jp,?_⟩
  intro n M inst hn ε hε he hs i j t ht hw hg U
  exact b n t _ ht hw (h n M hn ε hε he hs i j t ht hw).2

end
end SlabHeat3D
