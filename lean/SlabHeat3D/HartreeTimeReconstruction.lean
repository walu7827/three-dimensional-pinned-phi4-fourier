import SlabHeat3D.RightLineTruncation
namespace SlabHeat3D
open Complex MeasureTheory
noncomputable section

theorem cut_ballistic_exponential {α B : ℝ} (ha : 0<α) (hb : 0≤B) :
    ∃ D : ℝ,0<D ∧ ∀ (n : ℕ) (t : ℝ),0≤t → t≤B*n →
    (1+t)*Real.exp (-α*(↑(n/5):ℝ))≤D*Real.exp (-(α/10)*(n:ℝ)) := by
  let L := 1+10*B/α
  have lp : 0<L := by dsimp only [L]; positivity
  refine ⟨L*Real.exp (4*α/5),mul_pos lp (Real.exp_pos _),?_⟩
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

/-- The original uncut Hartree position response in the equation-(26) input
is recovered from the finite mirror terms on the right contour to exponential
accuracy throughout each prescribed ballistic time window. -/
theorem physical_hartree_time_reconstruction_on_narrow_lines {ν B : ℝ} (hν : 0<ν) (hb : 0≤B) :
    ∃ σ : ℝ,0<σ ∧ ∀ η : ℝ,0<η → η≤σ →
    ∃ E c D : ℝ,0<E ∧ 3*E<ν^4 ∧ 0<c ∧ 0<D ∧ ∃ J N : ℕ,0<J ∧
    ∀ (n M : ℕ) [NeZero M],N≤n → ∀ (ε : ℝ) (hε : 0≤ε) (_ : ε≤E) (hs : 3*ε<ν^4)
      (i j : Site n M) (t : ℝ),0≤t → t≤B*n →
      let hg : (0:ℝ)≤1 := by norm_num
      let U := hartreeEnergyRoot n M hν hg hε hs
      ‖(positionReading U U⁻¹ t i j:ℂ)-finiteRightReading hν hε hs i j J η t‖≤D*Real.exp (-c*(n:ℝ)) := by
  obtain ⟨σ,sp,choose⟩ := physical_right_line_truncation_on_narrow_lines hν hb
  refine ⟨σ,sp,?_⟩
  intro η ep inside
  obtain ⟨E,K,Ep,sm,kp,J,N,jp,right⟩ := choose η ep inside
  have hg : (0:ℝ)≤1 := by norm_num
  obtain ⟨α,ap,A,hA,cut⟩ := physical_cutoff_dynamics hν hg sm
  obtain ⟨L,lp,win⟩ := cut_ballistic_exponential ap hb
  let c := min 1 (α/10)
  let P := 1/ν^4+1/ν^3
  have pp : 0<P := by dsimp only [P]; positivity
  have cp : 0<c := lt_min zero_lt_one (by positivity)
  let D := A*E*P*L+K
  have Dp : 0<D := by dsimp only [D]; positivity
  refine ⟨E,c,D,Ep,sm,cp,Dp,J,N,jp,?_⟩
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

theorem physical_hartree_time_reconstruction {ν B : ℝ} (hν : 0<ν) (hb : 0≤B) :
    ∃ η E c D : ℝ,0<η ∧ 0<E ∧ 3*E<ν^4 ∧ 0<c ∧ 0<D ∧ ∃ J N : ℕ,0<J ∧
    ∀ (n M : ℕ) [NeZero M],N≤n → ∀ (ε : ℝ) (hε : 0≤ε) (_ : ε≤E) (hs : 3*ε<ν^4)
      (i j : Site n M) (t : ℝ),0≤t → t≤B*n →
      let hg : (0:ℝ)≤1 := by norm_num
      let U := hartreeEnergyRoot n M hν hg hε hs
      ‖(positionReading U U⁻¹ t i j:ℂ)-finiteRightReading hν hε hs i j J η t‖≤D*Real.exp (-c*(n:ℝ)) := by
  obtain ⟨σ,sp,choose⟩ := physical_hartree_time_reconstruction_on_narrow_lines hν hb
  obtain ⟨E,c,D,data⟩ := choose σ sp le_rfl
  exact ⟨σ,E,c,D,sp,data⟩

end
end SlabHeat3D
