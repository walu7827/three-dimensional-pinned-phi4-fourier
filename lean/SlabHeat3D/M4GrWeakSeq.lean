import SlabHeat3D.M4TopWeak
import SlabHeat3D.M4WeakBound
import SlabHeat3D.M4AsympCut
import SlabHeat3D.M4SubExp
import SlabHeat3D.QuantPeak

/-!
# M4: le:gr-weak along the sequence, at the top of the test

growing.tex, le:gr-weak, with the scales of technical.tex: the test runs through degree
`d_*=2(m_*+1)` and the last rise of the test is read at `j=2(m+2)+2`, `m=m_{\rm test}`.
`grWeak_seq`: along the sequence, for every test `x`,
`d(x_{m+2})\le(‖x‖+‖Π_W𝒦^*x‖)\,n^{-1/2}e^{C(k+1)^5}`. The conditions of `slab_gr_weak` hold
eventually: the decay of the position maximum (`slab_position_decay_q`), `ε\le L/\sqrt n`,
`m+2\le2k+5` (`h_*\le32\log(k+1)+2`), `20C_1(k+1)^5\le\log n` (`coarse_cut11`) and the two
smallness conditions on `m_*` (`coarse_mStar_exp`).
-/

namespace SlabHeat3D
open Filter Topology Finset Set Tensor FiniteMin
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {nS : ℕ → ℕ}

theorem rpow_quarter_mul_inv_sqrt {x : ℝ} (hx : 0<x) : x^((1:ℝ)/4)*(Real.sqrt x)⁻¹=x^(-((1:ℝ)/4)) := by
  rw [Real.sqrt_eq_rpow,← Real.rpow_neg hx.le,← Real.rpow_add hx]; norm_num

/-- `h_*\le k+3` eventually. -/
theorem hStar_le_ev (hn : Tendsto nS atTop atTop) : ∀ᶠ k in atTop,hStar (nS k) ≤ cutDegree (nS k)+3 := by
  filter_upwards [(cutDegree_seq hn).eventually (eventually_ge_atTop (4096:ℝ))] with k hk
  set K := (cutDegree (nS k):ℝ)
  have h1 : (hStar (nS k):ℝ) ≤ penN (nS k)+1 := by exact_mod_cast hStar_le _
  have h2 := penN_le (nS k)
  have h3 : Real.log (K+1) ≤ 2*Real.sqrt (K+1) := log_le_two_sqrt (by linarith)
  have h4 : 64*Real.sqrt (K+1) ≤ K+1 := by
    have hs := Real.sq_sqrt (by linarith : (0:ℝ) ≤ K+1)
    have : 64 ≤ Real.sqrt (K+1) := Real.le_sqrt_of_sq_le (by linarith)
    nlinarith [Real.sqrt_nonneg (K+1)]
  have : ((hStar (nS k):ℕ):ℝ) ≤ ((cutDegree (nS k)+3:ℕ):ℝ) := by push_cast; linarith
  exact_mod_cast this

set_option maxHeartbeats 8000000 in
/-- **le:gr-weak along the sequence, at the top of the test.** -/
theorem grWeak_seq {ν : ℝ} (p : 0<ν) (nS MS : ℕ → ℕ) [∀ k,NeZero (MS k)] (εS : ℕ → ℝ)
    (hn : Tendsto nS atTop atTop) {aM : ℝ} (haM : 0<aM) (hM : ∀ k,aM*(nS k:ℝ) ≤ MS k)
    (hε0 : ∀ k,0 ≤ εS k) (hs : ∀ k,3*εS k<ν^4) (hε : Tendsto εS atTop (𝓝 0)) {ℓ : ℝ}
    (hnε : Tendsto (fun k => (nS k:ℝ)*εS k^2) atTop (𝓝 ℓ)) :
    ∃ Cw : ℝ,0 ≤ Cw ∧ ∀ᶠ k in atTop,
      ∀ (x : gibbsPolynomialSpace (n:=nS k) (M:=MS k) p zero_le_one (hε0 k) (2*(mStar (nS k)+1)))
        (xc : (j : ℕ) → SlotArray (SlabCoord (Site (nS k) (MS k))) (2*j+2)) (_ : ∀ j,SlotSymmetric (xc j))
        (_ : ∀ j (hj : j ≤ mStar (nS k)),
          (slotObservable p zero_le_one (hε0 k) (hartreeEnergyRoot (nS k) (MS k) p zero_le_one (hε0 k) (hs k))
            (xc j)).val=((grV (n:=nS k) (M:=MS k) p zero_le_one (hε0 k) (mStar (nS k)) ⟨j+1,by omega⟩ x :
              gibbsPolynomialSpace (n:=nS k) (M:=MS k) p zero_le_one (hε0 k) (2*(mStar (nS k)+1))) :
                MeasureTheory.Lp ℝ 2 (gibbs (nS k) (MS k) ν 1 (εS k)))),
      dRead (hartreeEnergyRoot (nS k) (MS k) p zero_le_one (hε0 k) (hs k))
          (WithLp.toLp 2 (xc (mTest (nS k)+2)) : Ten (SlabCoord (Site (nS k) (MS k))) (2*(mTest (nS k)+2)+2)) ≤
        (‖x‖+‖projW (n:=nS k) (M:=MS k) p zero_le_one (hε0 k) (mStar (nS k))
          (ContinuousLinearMap.adjoint (kgV (n:=nS k) (M:=MS k) p zero_le_one (hε0 k) (mStar (nS k)+1)) x)‖)*
        ((Real.sqrt (nS k))⁻¹*Real.exp (Cw*((cutDegree (nS k):ℝ)+1)^5)) := by
  classical
  obtain ⟨ℓ1,hℓ1⟩ := hnε.bddAbove_range
  have hnε1 : ∀ k,(nS k:ℝ)*εS k^2 ≤ ℓ1 := fun k => hℓ1 ⟨k,rfl⟩
  have hℓ10 : 0 ≤ ℓ1 := (by positivity : (0:ℝ) ≤ (nS 0:ℝ)*εS 0^2).trans (hnε1 0)
  have hM' : ∀ k,(nS k:ℝ) ≤ (1/aM)*MS k := fun k => by
    rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ haM,mul_comm]; exact hM k
  obtain ⟨E0,c,hE0,-,hc,hdec⟩ := slab_position_decay_q p (A:=1/aM) (by positivity)
  set C := Real.exp (c*(1+1)) with hCd
  have hC : 0 < C := Real.exp_pos _
  set L := Real.sqrt ℓ1 with hLd
  have hL : 0 ≤ L := Real.sqrt_nonneg _
  set Cg := max (diagonalExponent ν 1) 0 with hCgd
  have hCg0 : 0 ≤ Cg := le_max_right _ _
  obtain ⟨C1,hC1,hEA⟩ := weak_C1_exists p hC hL hCg0
  obtain ⟨C2,-,hC2⟩ := second_C2_exists p hL hCg0
  set Cw := Real.log (15+physRowConst ν^2*Real.sqrt 2)+2*C1 with hCwd
  have hCw : 0 ≤ Cw := by
    have : 0 ≤ Real.log (15+physRowConst ν^2*Real.sqrt 2) := Real.log_nonneg (by
      have h := mul_nonneg (sq_nonneg (physRowConst ν)) (Real.sqrt_nonneg 2); linarith)
    linarith
  refine ⟨Cw,hCw,?_⟩
  -- the eventual conditions
  have e1 : ∀ᶠ k in atTop,εS k ≤ E0 := hε.eventually (Iic_mem_nhds hE0)
  have e2 := hStar_le_ev hn
  have e3 := coarse_cut11 hn (C:=20*C1) (by positivity) 1 one_pos
  have e5 := coarse_mStar_exp nS hn (C:=81*Cg) (by positivity) (1/4) (by norm_num)
  have e6 := coarse_mStar_exp nS hn (C:=1) zero_le_one (1/4) (by norm_num)
  have e7 : ∀ᶠ k in atTop,(nS k:ℝ)^(-((1:ℝ)/4)) ≤ 1/(10*(L+1)*(24/ν^4+1)) :=
    ((negl_rpow (nS:=nS) (1/4) (by norm_num)).tendsto hn).eventually (Iic_mem_nhds (by positivity))
  have e8 := npos_eventually hn
  filter_upwards [e1,e2,e3,e5,e6,e7,e8] with k h1 h2 h3 h5 h6 h7 h8
  set n := nS k
  have hn0 : (0:ℝ) < n := by linarith
  have hnN : 0 < n := by exact_mod_cast hn0
  set K := (cutDegree n:ℝ) with hKd
  have hK : 0 ≤ K := Nat.cast_nonneg _
  set m := mStar n
  -- `ε\le L/\sqrt n`
  have hεL : εS k ≤ L/Real.sqrt n := by
    rw [hLd,le_div_iff₀ (Real.sqrt_pos.2 hn0)]
    have : εS k*Real.sqrt n=Real.sqrt (εS k^2*n) := by
      rw [Real.sqrt_mul' _ hn0.le,Real.sqrt_sq (hε0 k)]
    rw [this]; exact Real.sqrt_le_sqrt (by linarith [hnε1 k])
  have hεL' : εS k ≤ L*(Real.sqrt n)⁻¹ := by rwa [← div_eq_mul_inv]
  have decay : ∀ u ∈ Icc (0:ℝ) n,positionMaximum (hartreeEnergyRoot n (MS k) p zero_le_one (hε0 k) (hs k))
      (hartreeEnergyRoot n (MS k) p zero_le_one (hε0 k) (hs k))⁻¹ u ≤ C*(1+u)^(-((7:ℝ)/6)) := fun u hu =>
    hdec 1 zero_le_one n (MS k) (hM' k) (εS k) (hε0 k) h1 (hs k) u hu.1 (by rw [one_mul]; exact hu.2)
  have hi : mTest n+1 ≤ 2*cutDegree n+4 := by unfold mTest; omega
  -- `⌈10k+1000\log(2+\log n)⌉\le m+1`
  have hm : (⌈10*K+1000*Real.log (2+Real.log n)⌉₊:ℝ) ≤ m+1 := by
    have hpos : 0 < 10*K+1000*Real.log (2+Real.log n) := by
      have : 0 < Real.log (2+Real.log n) := Real.log_pos (by linarith [Real.log_natCast_nonneg n])
      positivity
    have : 1 ≤ ⌈10*K+1000*Real.log (2+Real.log n)⌉₊ := Nat.one_le_iff_ne_zero.2 (by
      rw [Ne,Nat.ceil_eq_zero,not_le]; exact hpos)
    have e : ⌈10*K+1000*Real.log (2+Real.log n)⌉₊=m+1 := by
      show _=mStar n+1
      unfold mStar
      rw [hKd] at this ⊢
      omega
    rw [e]; push_cast; rfl
  -- `20C_1(k+1)^5\le\log n`
  have hlog : 20*(C1*(K+1)^5) ≤ Real.log n := by
    have h := h3
    rw [Real.rpow_one,abs_of_pos (Real.exp_pos _)] at h
    have h' := Real.log_le_log (Real.exp_pos _) h
    rw [Real.log_exp] at h'
    have hp : (K+1)^5 ≤ (K+1)^11 := pow_le_pow_right₀ (by linarith) (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_left hp (by positivity : (0:ℝ) ≤ 20*C1)]
  have hq := rpow_quarter_mul_inv_sqrt hn0
  have hnq : 0 < (n:ℝ)^((1:ℝ)/4) := Real.rpow_pos_of_pos hn0 _
  have hnm : 0 ≤ (n:ℝ)^(-((1:ℝ)/4)) := (Real.rpow_pos_of_pos hn0 _).le
  have hm1 : (1:ℝ) ≤ (m:ℝ)+1 := by have := Nat.cast_nonneg (α:=ℝ) m; linarith
  -- the first smallness condition
  have small : εS k*Real.exp (Cg*(((2*(m+1):ℕ):ℝ)+1)^4) ≤ 1/10 := by
    rw [abs_of_pos (Real.exp_pos _)] at h5
    have hb : Real.exp (Cg*(((2*(m+1):ℕ):ℝ)+1)^4) ≤ Real.exp (81*Cg*((m:ℝ)+1)^4) := by
      refine Real.exp_le_exp.2 ?_
      have : (((2*(m+1):ℕ):ℝ)+1)^4 ≤ 81*((m:ℝ)+1)^4 := by
        have h0 : (((2*(m+1):ℕ):ℝ)+1) ≤ 3*((m:ℝ)+1) := by push_cast; linarith
        calc (((2*(m+1):ℕ):ℝ)+1)^4 ≤ (3*((m:ℝ)+1))^4 := pow_le_pow_left₀ (by positivity) h0 4
          _ = _ := by ring
      nlinarith
    calc εS k*Real.exp (Cg*(((2*(m+1):ℕ):ℝ)+1)^4) ≤ (L*(Real.sqrt n)⁻¹)*(n:ℝ)^((1:ℝ)/4) :=
          mul_le_mul hεL' (hb.trans h5) (Real.exp_pos _).le (by positivity)
      _ = L*(n:ℝ)^(-((1:ℝ)/4)) := by rw [← hq]; ring
      _ ≤ (L+1)*(1/(10*(L+1)*(24/ν^4+1))) := mul_le_mul (by linarith) h7 hnm (by linarith)
      _ ≤ 1/10 := by
          have : 0 < 24/ν^4 := by positivity
          rw [show (L+1)*(1/(10*(L+1)*(24/ν^4+1)))=1/(10*(24/ν^4+1)) by field_simp]
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  -- the second smallness condition
  have hεN : 6*(εS k/ν^4)*(((2*(m+1))^2:ℕ):ℝ) ≤ 1 := by
    rw [abs_of_pos (Real.exp_pos _),one_mul] at h6
    have hb : (((2*(m+1))^2:ℕ):ℝ) ≤ 4*(n:ℝ)^((1:ℝ)/4) := by
      have h0 : ((m:ℝ)+1)^2 ≤ ((m:ℝ)+1)^4 := pow_le_pow_right₀ hm1 (by norm_num)
      have h0' : ((m:ℝ)+1)^4 ≤ Real.exp (((m:ℝ)+1)^4) := by
        have := Real.add_one_le_exp (((m:ℝ)+1)^4); linarith
      push_cast; nlinarith
    have hν4 : 0 < ν^4 := by positivity
    calc 6*(εS k/ν^4)*(((2*(m+1))^2:ℕ):ℝ) ≤ 6*((L*(Real.sqrt n)⁻¹)/ν^4)*(4*(n:ℝ)^((1:ℝ)/4)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hεL' hν4.le) (by norm_num)) hb
            (Nat.cast_nonneg _) (by positivity)
      _ = 24/ν^4*(L*(n:ℝ)^(-((1:ℝ)/4))) := by rw [← hq]; field_simp; ring
      _ ≤ (24/ν^4+1)*((L+1)*(1/(10*(L+1)*(24/ν^4+1)))) := by
          refine mul_le_mul (by linarith) (mul_le_mul (by linarith) h7 hnm (by linarith)) (by positivity) (by positivity)
      _ ≤ 1 := by
          rw [show (24/ν^4+1)*((L+1)*(1/(10*(L+1)*(24/ν^4+1))))=1/10 by field_simp]; norm_num
  intro x xc hxc exc
  exact dRead_test_le p (hε0 k) (hs k) hC hL (le_max_left _ _) hCg0 hC1 hEA hC2 hnN hεL decay hi hm hlog small hεN
    x xc hxc exc

end
end SlabHeat3D
