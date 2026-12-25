import SlabHeat3D.M4RecBounded
import SlabHeat3D.M4RiseQuant

/-!
# M4: le:gr-coarse at one `n`

growing.tex, le:gr-coarse: at the scales `i≤m≤C(1+k)`, `l≤P_*`, `R=B_*≤k+1`, `T=T_*`,
`‖Z_{i,l}(r)‖≤e^{Ck^{11}u_*^3}RX_χ‖S_0‖`. `coarseB_exp_le` is the count of `coarse_coarseB`
at one `n`; `rec_slab_exp` combines it with `rec_slab_coarse_le`, the rise cost
(`riseK_le`, `riseQ_le`, `rise_cost_quant`, decay constant `e^{c(1+R)}` of
`slab_position_decay_q`) and the insertion cost (`insert_cost_exp`, `gr_P_cost`).
-/

namespace SlabHeat3D
open Filter
noncomputable section

/-- **The count of le:gr-coarse at one `n`.** -/
theorem coarseB_exp_le (n : ℕ) {k : ℕ → ℝ} {q X C1 C2 : ℝ} {i l : ℕ} (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2)
    (hk : ∀ i' < i,0 ≤ k i' ∧ k i' ≤ Real.exp (C1*(1+(cutDegree n:ℝ)^2*cutU n)))
    (hq0 : 0 ≤ q) (hq : q ≤ Real.exp (C1*(1+(cutDegree n:ℝ)^2*cutU n))) (hX0 : 0 ≤ X)
    (hi : (i:ℝ) ≤ C2*(1+(cutDegree n:ℝ))) (hl : (l:ℝ) ≤ (cutDegree n:ℝ)^8*cutU n^2+1) :
    coarseB k q X i l ≤ Real.exp ((48*((C2+1)*(1+C1)))*(1+(cutDegree n:ℝ)^11*cutU n^3))*X := by
  set kk := (cutDegree n:ℝ)
  set u := cutU n
  have k0 : 0 ≤ kk := Nat.cast_nonneg _
  have u0 : 0 ≤ u := cutU_nonneg _
  set Kq := Real.exp (C1*(1+kk^2*u))
  have Kq0 : 0 ≤ Kq := (Real.exp_pos _).le
  have b1 := coarseB_le (k:=k) hq0 hX0 Kq0 i l hk
  have b2 : (2:ℝ)^(i+l)*Kq^i*q^l ≤ (2*Kq)^(i+l) := by
    rw [mul_pow,pow_add Kq,mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq0 hq _) (by positivity))
      (by positivity)
  have b3 : (2*Kq)^(i+l) ≤ Real.exp (((i+l:ℕ):ℝ)*(1+C1*(1+kk^2*u))) := by
    have h2 : 2*Kq ≤ Real.exp (1+C1*(1+kk^2*u)) := by
      rw [Real.exp_add]
      exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (1:ℝ)]) Kq0
    refine (pow_le_pow_left₀ (by positivity) h2 _).trans (le_of_eq ?_)
    rw [← Real.exp_nat_mul]
  have b4 : ((i+l:ℕ):ℝ)*(1+C1*(1+kk^2*u)) ≤ (48*((C2+1)*(1+C1)))*(1+kk^11*u^3) := by
    have hN : ((i+l:ℕ):ℝ) ≤ (C2+1)*(1+kk+kk^8*u^2) := by
      push_cast
      have : 0 ≤ kk^8*u^2 := by positivity
      nlinarith
    have hF : 1+C1*(1+kk^2*u) ≤ (1+C1)*(1+kk^2*u) := by
      nlinarith [mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) u0]
    have c := coarse_count_le n
    have F0 : 0 ≤ 1+C1*(1+kk^2*u) := by positivity
    calc ((i+l:ℕ):ℝ)*(1+C1*(1+kk^2*u)) ≤ ((C2+1)*(1+kk+kk^8*u^2))*((1+C1)*(1+kk^2*u)) :=
          mul_le_mul hN hF F0 (by positivity)
      _ = ((C2+1)*(1+C1))*((1+kk+kk^8*u^2)*(1+kk^2*u)) := by ring
      _ ≤ ((C2+1)*(1+C1))*(48*(1+kk^11*u^3)) := mul_le_mul_of_nonneg_left c (by positivity)
      _ = (48*((C2+1)*(1+C1)))*(1+kk^11*u^3) := by ring
  have b5 := (b2.trans b3).trans (Real.exp_le_exp.2 b4)
  exact b1.trans (mul_le_mul_of_nonneg_right b5 hX0)

theorem exp_mono_coef {a b x : ℝ} (hab : a ≤ b) (hx : 0 ≤ x) : Real.exp (a*x) ≤ Real.exp (b*x) :=
  Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hab hx)

end

section slab
open Finset Tensor FiniteMin Matrix
variable {n M : ℕ} [NeZero M] {ν ε : ℝ} (hν : 0<ν) (hε : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one hε hs

/-- The exponent of le:gr-coarse at one `n`. -/
noncomputable def recE (ν b c Cp C2 C3 : ℝ) : ℝ :=
  48*((C2+1)*(1+(2*(2*C2+4+b+(riseQ ν 1+2*c))+(8*Cp*C3+2*b))))

/-- **le:gr-coarse at one `n`**: at `i≤m≤C_2(1+k)`, `l≤k^8u_*^2+1`, `R≤k+1`, with the decay
constant `e^{c(1+R)}` and `‖𝒫_{2i+4}‖≤p≤e^{C_p(2m+5)log(2+T_*)}`,
`‖Z_{i,l}(r)‖≤e^{E(1+k^{11}u_*^3)}RX_χ‖S_0‖`. -/
theorem rec_slab_exp (hn : 0<n) (b0 H : ℝ) (sc : ℕ → ℝ) {ι : Type*} [Fintype ι] (a τ : ι → ℝ)
    (z : ι → ℤ × ℤ) {χ : ℝ → ℝ} (hχ : Continuous χ) (S0 : Ten (SlabCoord (Site n M)) 4)
    {R p Xχ b c Cp C2 C3 : ℝ} (m : ℕ) (hs0 : ∀ i,0 ≤ sc i) (hR : 0 ≤ R)
    (hRk : R ≤ (cutDegree n:ℝ)+1) (hb0 : 0 ≤ b0) (hbb : b0 ≤ b) (hnb : (n:ℝ)*ε^2 ≤ b) (hp0 : 0 ≤ p)
    (hc0 : 0 ≤ c) (hCp : 0 ≤ Cp) (hC2 : 0 ≤ C2) (hC3 : 0 ≤ C3)
    (hX : ∀ u ∈ Set.Icc 0 R,|χ u| ≤ Xχ)
    (hP : ∀ i ≤ m,∀ v,‖grP U H a τ z (2*i+4) v‖ ≤ p*‖v‖)
    (hp : p ≤ Real.exp (Cp*(((2*m+4:ℕ):ℝ)+1)*Real.log (2+Real.exp ((cutDegree n:ℝ)*cutU n))))
    (hm : (m:ℝ) ≤ C2*(1+(cutDegree n:ℝ))) (hj : ((2*m+4:ℕ):ℝ)+1 ≤ C3*(1+(cutDegree n:ℝ)))
    (decay : ∀ u ∈ Set.Icc (0:ℝ) (n*R),
      positionMaximum U U⁻¹ u≤Real.exp (c*(1+R))*(1+u)^(-((7:ℝ)/6))) :
    ∀ i ≤ m,∀ l : ℕ,(l:ℝ) ≤ (cutDegree n:ℝ)^8*cutU n^2+1 → ∀ r ∈ Set.Icc 0 R,
      ‖recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i l r‖ ≤
        Real.exp (recE ν b c Cp C2 C3*(1+(cutDegree n:ℝ)^11*cutU n^3))*(R*(Xχ*‖S0‖)) := by
  intro i hi l hl r hr
  set kk := (cutDegree n:ℝ)
  set u := cutU n
  have k0 : 0 ≤ kk := Nat.cast_nonneg _
  have u0 : 0 ≤ u := cutU_nonneg _
  have w0 : 0 ≤ 1+kk^2*u := by positivity
  set C := Real.exp (c*(1+R))
  have hC : 0 < C := Real.exp_pos _
  have C1' : 1 ≤ C := Real.one_le_exp (by positivity)
  have hXn : 0 ≤ Xχ := (abs_nonneg _).trans (hX 0 ⟨le_rfl,hR⟩)
  have b0' : 0 ≤ b := le_trans (by positivity) hnb
  have Q1 : 0 ≤ riseQ ν 1 := by
    have := EulerSum.mixed_cost_pos (ν:=ν) zero_lt_one
    unfold riseQ; have := physRowConst_nonneg ν; positivity
  have hQ : 0 ≤ riseQ ν C := by
    have := EulerSum.mixed_cost_pos (ν:=ν) hC
    unfold riseQ; have := physRowConst_nonneg ν; positivity
  set CQ := riseQ ν 1+2*c
  have hQe : riseQ ν C ≤ Real.exp (CQ*(1+kk)) := by
    have a1 := riseQ_le (ν:=ν) hC
    rw [max_eq_right C1'] at a1
    have a2 : riseQ ν 1 ≤ Real.exp (riseQ ν 1) := by linarith [Real.add_one_le_exp (riseQ ν 1)]
    have a3 := mul_le_mul a2 (le_refl C) hC.le (Real.exp_pos _).le
    rw [← Real.exp_add] at a3
    refine a1.trans (a3.trans (Real.exp_le_exp.2 ?_))
    nlinarith
  set C1r := 2*(2*C2+4+b+CQ)
  set C1q := 8*Cp*C3+2*b
  set C1 := C1r+C1q
  have r0 : 0 ≤ C1r := by positivity
  have q0 : 0 ≤ C1q := by positivity
  have hk : ∀ i' < i,0 ≤ riseK n ν ε C R i' ∧ riseK n ν ε C R i' ≤ Real.exp (C1*(1+kk^2*u)) := by
    intro i' hi'
    refine ⟨by unfold riseK; positivity,?_⟩
    have hi'' : (i':ℝ) ≤ C2*(1+kk) := by
      have : (i':ℝ) ≤ m := by exact_mod_cast (show i' ≤ m by omega)
      linarith
    have e1 := riseK_le hn hQ hR hnb i'
    have e2 := rise_cost_quant (n:=n) hQ hQe (by positivity) b0' hC2 hR hRk hi''
    exact (e1.trans e2).trans (exp_mono_coef (by linarith) w0)
  have hq : b0*p*R ≤ Real.exp (C1*(1+kk^2*u)) :=
    (insert_cost_exp (n:=n) (j:=2*m+4) hb0 hbb hp0 hCp hC3 hR hRk hp hj).trans
      (exp_mono_coef (by linarith) w0)
  have hi2 : (i:ℝ) ≤ C2*(1+kk) := le_trans (by exact_mod_cast hi) hm
  have B := rec_slab_coarse_le hν hε hs m hn b0 H sc a τ z hχ S0 hs0 hC hR hb0 hp0 hX hP decay i hi l r hr
  refine B.trans ((coarseB_exp_le n (by positivity) hC2 hk (by positivity) hq (by positivity) hi2 hl).trans
    (le_of_eq ?_))
  simp only [recE,C1,C1r,C1q,CQ,kk,u]

end slab
end SlabHeat3D
