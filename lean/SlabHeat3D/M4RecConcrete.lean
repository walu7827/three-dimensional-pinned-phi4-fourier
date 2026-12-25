import SlabHeat3D.M4RecExp
import SlabHeat3D.QuantPeak

/-!
# M4: le:gr-coarse with the decay and insertion constants supplied

`rec_slab_exp` with the constants of `slab_position_decay_q` (decay `e^{c(1+R)}` on
`[0,nR]`, for `n≤AM`, `ε≤E`) and of `gr_P_cost` (`‖𝒫_j‖≤e^{C(j+1)log(2+T)}` for the
insertion `𝒫` at scale `H=T^{C_0}`, `∑|a|,|τ|≤T^{C_0}`), at `T=T_*=e^{ku_*}≥2`:
`rec_slab_concrete` gives one exponent `E'` with `‖Z_{i,l}(r)‖≤e^{E'(1+k^{11}u_*^3)}RX_χ‖S_0‖`
for `i≤m≤C_2(1+k)`, `l≤k^8u_*^2+1`, `R≤k+1`.
-/

namespace SlabHeat3D
open Finset Tensor FiniteMin Matrix

/-- **le:gr-coarse, constants supplied.** -/
theorem rec_slab_concrete {ν A : ℝ} (hν : 0<ν) (hA : 0 ≤ A) (C0 b C2 : ℝ) (hC0 : 0 ≤ C0) (hC2 : 0 ≤ C2) :
    ∃ E E' : ℝ,0<E ∧ 3*E<ν^4 ∧ ∀ (n M : ℕ) [NeZero M],0<n → (n:ℝ) ≤ A*M →
    ∀ (ε : ℝ) (hε : 0≤ε),ε ≤ E → ∀ (hs : 3*ε<ν^4),(n:ℝ)*ε^2 ≤ b →
    2 ≤ Real.exp ((cutDegree n:ℝ)*cutU n) →
    ∀ (b0 : ℝ) (sc : ℕ → ℝ) {ι : Type} [Fintype ι] (a τ : ι → ℝ) (z : ι → ℤ × ℤ)
      {χ : ℝ → ℝ} (_ : Continuous χ) (S0 : Ten (SlabCoord (Site n M)) 4) {R Xχ : ℝ} (m : ℕ),
    (∀ i,0 ≤ sc i) → 0 ≤ R → R ≤ (cutDegree n:ℝ)+1 → 0 ≤ b0 → b0 ≤ b →
    (∀ u ∈ Set.Icc 0 R,|χ u| ≤ Xχ) →
    ∑ i,|a i| ≤ Real.exp ((cutDegree n:ℝ)*cutU n)^C0 →
    (∀ i,|τ i| ≤ Real.exp ((cutDegree n:ℝ)*cutU n)^C0) →
    (m:ℝ) ≤ C2*(1+(cutDegree n:ℝ)) →
    ∀ i ≤ m,∀ l : ℕ,(l:ℝ) ≤ (cutDegree n:ℝ)^8*cutU n^2+1 → ∀ r ∈ Set.Icc 0 R,
      ‖recSlab (hartreeEnergyRoot n M hν zero_le_one hε hs) (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹
        ε b0 (Real.exp ((cutDegree n:ℝ)*cutU n)^C0) sc a τ z χ S0 i l r‖ ≤
        Real.exp (E'*(1+(cutDegree n:ℝ)^11*cutU n^3))*(R*(Xχ*‖S0‖)) := by
  obtain ⟨E,c,hE,hE4,hc,hdec⟩ := slab_position_decay_q hν hA
  obtain ⟨Cg,hg⟩ := gr_P_cost hν C0 hC0
  set Cp := max Cg 0
  refine ⟨E,recE ν b c Cp C2 (2*C2+5),hE,hE4,?_⟩
  intro n M _ hn hnA ε hε hεE hs hnb hT b0 sc ι _ a τ z χ hχ S0 R Xχ m hs0 hR hRk hb0 hbb hX ha hτ hm
  set T := Real.exp ((cutDegree n:ℝ)*cutU n)
  set p := Real.exp (Cp*(((2*m+4:ℕ):ℝ)+1)*Real.log (2+T))
  have lT : 0 ≤ Real.log (2+T) := Real.log_nonneg (by linarith [Real.exp_pos ((cutDegree n:ℝ)*cutU n)])
  have k0 : 0 ≤ (cutDegree n:ℝ) := Nat.cast_nonneg _
  have hP : ∀ i ≤ m,∀ v,‖grP (hartreeEnergyRoot n M hν zero_le_one hε hs) (T^C0) a τ z (2*i+4) v‖ ≤ p*‖v‖ := by
    intro i hi v
    refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    refine (hg T hT a τ z (2*i+4) ha hτ n M hε hs).trans (Real.exp_le_exp.2 ?_)
    have h1 : (((2*i+4:ℕ):ℝ)+1) ≤ (((2*m+4:ℕ):ℝ)+1) := by
      have : 2*i+4 ≤ 2*m+4 := by omega
      exact_mod_cast Nat.add_le_add_right this 1
    have e : Cg*((((2*i+4:ℕ):ℝ))+1)*Real.log (2+T) ≤ Cp*((((2*i+4:ℕ):ℝ))+1)*Real.log (2+T) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) lT
    refine e.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (le_max_right _ _)) lT)
  have hj : ((2*m+4:ℕ):ℝ)+1 ≤ (2*C2+5)*(1+(cutDegree n:ℝ)) := by push_cast; nlinarith
  have decay : ∀ u ∈ Set.Icc (0:ℝ) (n*R),
      positionMaximum (hartreeEnergyRoot n M hν zero_le_one hε hs)
        (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹ u ≤ Real.exp (c*(1+R))*(1+u)^(-((7:ℝ)/6)) := by
    intro u hu
    exact hdec R hR n M hnA ε hε hεE hs u hu.1 (by rw [mul_comm]; exact hu.2)
  exact rec_slab_exp hν hε hs hn b0 (T^C0) sc a τ z hχ S0 m hs0 hR hRk hb0 hbb hnb (Real.exp_pos _).le
    hc (le_max_right _ _) hC2 (by positivity) hX hP le_rfl hm hj decay

end SlabHeat3D
