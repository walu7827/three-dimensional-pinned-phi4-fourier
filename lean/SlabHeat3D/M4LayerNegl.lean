import SlabHeat3D.M4LayerCoarse
import SlabHeat3D.M4Asymp

/-!
# M4: the layer bound is negligible along slab sequences

technical.tex: "the face restriction of Lemma le:gr-layer still gives `n^{-1/32+o(1)}`"; growing.tex,
le:gr-layer third bound with `δ=n^{-1/8}`: `n^{-1/16+o(1)}`. Here, along a slab sequence with
`nε^2\le\ell_1` and a coarse input `F` (`‖Z‖+\sqrt n‖𝖢_jZ‖\le F`) and coarse degree `j`:
`ε` is negligible (`negl_eps`), and the layer bound `layerB` with `δ=n^{-1/8}` is negligible
(`negl_layerB`). The mass on a single layer is then `n^{-c}` uniformly in the layer and the leg.
-/

namespace SlabHeat3D
open Filter Topology

variable {nS : ℕ → ℕ}

theorem Negl.sqrt' {f : ℕ → ℝ} (hf : Negl nS f) : Negl nS (fun k => Real.sqrt (f k)) := by
  obtain ⟨c,hc,h⟩ := hf
  refine ⟨c/2,by positivity,?_⟩
  filter_upwards [h] with k hk
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  have h0 : (0:ℝ) ≤ nS k := Nat.cast_nonneg _
  calc Real.sqrt (f k) ≤ Real.sqrt (|f k|) := Real.sqrt_le_sqrt (le_abs_self _)
    _ ≤ Real.sqrt ((nS k:ℝ)^(-c)) := Real.sqrt_le_sqrt hk
    _ = (nS k:ℝ)^(-(c/2)) := by
      rw [Real.sqrt_eq_rpow,← Real.rpow_mul h0]; ring_nf

/-- **`ε` is negligible** when `nε^2` is bounded. -/
theorem negl_eps (hn : Tendsto nS atTop atTop) {εS : ℕ → ℝ} {ℓ1 : ℝ} (hℓ : 0 ≤ ℓ1)
    (hnε : ∀ k,(nS k:ℝ)*εS k^2 ≤ ℓ1) : Negl nS εS := by
  refine ((negl_rpow (nS:=nS) (1/2) (by norm_num)).mul_coarse hn (Coarse.const hn (Real.sqrt ℓ1))).mono ?_
  filter_upwards [npos_eventually hn] with k hk
  have h0 : (0:ℝ) < nS k := by linarith
  have e : (nS k:ℝ)^(-(1/2:ℝ))=(Real.sqrt (nS k))⁻¹ := by
    rw [Real.rpow_neg h0.le,Real.sqrt_eq_rpow]
  rw [e,abs_of_nonneg (show 0 ≤ (Real.sqrt (nS k))⁻¹*Real.sqrt ℓ1 by positivity)]
  have hs : 0 < Real.sqrt (nS k) := Real.sqrt_pos.2 h0
  have : abs (εS k)*Real.sqrt (nS k) ≤ Real.sqrt ℓ1 := by
    rw [← Real.sqrt_sq_eq_abs,← Real.sqrt_mul (sq_nonneg _)]
    exact Real.sqrt_le_sqrt (by nlinarith [hnε k])
  rw [inv_mul_eq_div,le_div_iff₀ hs]; linarith

/-- **The layer bound with `δ=n^{-1/8}` is negligible.** -/
theorem negl_layerB (hn : Tendsto nS atTop atTop) {ν : ℝ} (hν : 0<ν) {εS FS : ℕ → ℝ} (jS : ℕ → ℕ) {ℓ1 : ℝ}
    (hℓ : 0 ≤ ℓ1) (hε0 : ∀ k,0 ≤ εS k) (hnε : ∀ k,(nS k:ℝ)*εS k^2 ≤ ℓ1) (hF0 : ∀ k,0 ≤ FS k)
    (hF : Coarse nS FS) (hj : Coarse nS (fun k => (jS k:ℝ))) :
    Negl nS (fun k => layerB ν (εS k) (nS k) ((nS k:ℝ)^(-(1/8:ℝ))) (jS k) (FS k)) := by
  set W := Real.sqrt (ν^2+12)
  set Cr := 3*(1/ν^2)/(2*ν)
  have hCr : 0 ≤ Cr := by positivity
  set G := fun k => FS k*(1+(jS k:ℝ)*Cr*Real.sqrt ℓ1+((jS k:ℝ)+1))
  set Hc := fun k => 4*(Real.sqrt W+1)*FS k^2+2*G k^2
  have hG : Coarse nS G := hF.mul hn ((Coarse.const hn 1).add hn
    (((hj.mul hn (Coarse.const hn Cr)).mul hn (Coarse.const hn (Real.sqrt ℓ1)))) |>.add hn (hj.add hn (Coarse.const hn 1)))
  have hH : Coarse nS Hc := ((Coarse.const hn _).mul hn (hF.pow hn 2)).add hn ((Coarse.const hn 2).mul hn (hG.pow hn 2))
  refine Negl.sqrt' (((negl_rpow (nS:=nS) (1/16) (by norm_num)).mul_coarse hn hH).mono ?_)
  filter_upwards [npos_eventually hn] with k hk
  have h0 : (0:ℝ) < nS k := by linarith
  set n := (nS k:ℝ)
  set F := FS k
  set j := (jS k:ℝ)
  have hF0' := hF0 k
  have hj0 : 0 ≤ j := Nat.cast_nonneg _
  have hW : 0 ≤ W := Real.sqrt_nonneg _
  set a := n^(-(1/16:ℝ))
  have ha0 : 0 < a := by positivity
  have ha1 : a ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hk (by norm_num)
  have e8 : n^(-(1/8:ℝ))=a^2 := by
    rw [← Real.rpow_natCast,← Real.rpow_mul h0.le]; norm_num
  have e4 : (Real.sqrt (Real.sqrt n))⁻¹=a^4 := by
    rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_mul h0.le,← Real.rpow_natCast,← Real.rpow_mul h0.le,
      ← Real.rpow_neg h0.le]; norm_num
  have e2 : 1/Real.sqrt n=a^8 := by
    rw [Real.sqrt_eq_rpow,one_div,← Real.rpow_neg h0.le,← Real.rpow_natCast,← Real.rpow_mul h0.le]; norm_num
  have e1 : 1/(n+1) ≤ a^16 := by
    have : a^16=1/n := by
      rw [← Real.rpow_natCast,← Real.rpow_mul h0.le,one_div]; norm_num; exact Real.rpow_neg_one n
    rw [this]; exact one_div_le_one_div_of_le h0 (by linarith)
  -- `ε\le\sqrt{\ell_1}a^8`
  have hε : εS k ≤ Real.sqrt ℓ1*a^8 := by
    have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 h0
    have : εS k*Real.sqrt n ≤ Real.sqrt ℓ1 := by
      rw [← abs_of_nonneg (hε0 k),← Real.sqrt_sq_eq_abs,← Real.sqrt_mul (sq_nonneg _)]
      exact Real.sqrt_le_sqrt (by nlinarith [hnε k])
    rw [← e2,mul_one_div,le_div_iff₀ hs]; exact this
  have hrs : rootShiftC ν (εS k)=Cr*εS k := by unfold rootShiftC; simp only [Cr]; ring
  have hsj : Real.sqrt j ≤ j+1 := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith
  -- the second part: `Y\le Ga^4`
  have hY : F/Real.sqrt n+j*rootShiftC ν (εS k)*F+Real.sqrt j*F*(Real.sqrt (Real.sqrt n))⁻¹ ≤ G k*a^4 := by
    rw [e4,div_eq_mul_one_div,e2,hrs]
    have a84 : a^8 ≤ a^4 := pow_le_pow_of_le_one ha0.le ha1 (by norm_num)
    have t1 : F*a^8 ≤ F*a^4 := mul_le_mul_of_nonneg_left a84 hF0'
    have t2 : j*(Cr*εS k)*F ≤ j*Cr*Real.sqrt ℓ1*F*a^4 := by
      have : εS k ≤ Real.sqrt ℓ1*a^4 := hε.trans (mul_le_mul_of_nonneg_left a84 (Real.sqrt_nonneg _))
      have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ j*Cr*F)
      nlinarith
    have t3 : Real.sqrt j*F*a^4 ≤ (j+1)*F*a^4 := by
      have : 0 ≤ F*a^4 := by positivity
      nlinarith
    simp only [G]; nlinarith
  have hY0 : 0 ≤ F/Real.sqrt n+j*rootShiftC ν (εS k)*F+Real.sqrt j*F*(Real.sqrt (Real.sqrt n))⁻¹ := by
    have : 0 ≤ rootShiftC ν (εS k) := by rw [hrs]; exact mul_nonneg hCr (hε0 k)
    positivity
  have hsq : Real.sqrt (n^(-(1/8:ℝ))*W) ≤ Real.sqrt W*a := by
    rw [e8,Real.sqrt_mul (by positivity),Real.sqrt_sq ha0.le,mul_comm]
  rw [abs_mul,abs_of_pos ha0]
  have hHk : 0 ≤ Hc k := by simp only [Hc]; positivity
  rw [abs_of_nonneg hHk,abs_of_nonneg (by positivity)]
  rw [show (2:ℝ)/(n^(-(1/8:ℝ)))^2=2/a^4 by rw [e8]; ring]
  have hfirst : 4*(Real.sqrt (n^(-(1/8:ℝ))*W)+1/(n+1))*F^2 ≤ a*(4*(Real.sqrt W+1)*F^2) := by
    have a16 : a^16 ≤ a := by
      calc a^16 ≤ a^1 := pow_le_pow_of_le_one ha0.le ha1 (by norm_num)
        _ = a := pow_one a
    have : Real.sqrt (n^(-(1/8:ℝ))*W)+1/(n+1) ≤ a*(Real.sqrt W+1) := by nlinarith
    have hF2 : 0 ≤ F^2 := sq_nonneg _
    nlinarith
  have hsecond : 2/a^4*(F/Real.sqrt n+j*rootShiftC ν (εS k)*F+Real.sqrt j*F*(Real.sqrt (Real.sqrt n))⁻¹)^2 ≤
      a*(2*G k^2) := by
    have h1 := pow_le_pow_left₀ hY0 hY 2
    have a4 : 0 < a^4 := by positivity
    rw [div_mul_eq_mul_div,div_le_iff₀ a4]
    have e : (G k*a^4)^2=G k^2*(a^4*a^4) := by ring
    have a44 : a^4*a^4 ≤ a*a^4 := by
      have : a^4 ≤ a := by
        calc a^4 ≤ a^1 := pow_le_pow_of_le_one ha0.le ha1 (by norm_num)
          _ = a := pow_one a
      exact mul_le_mul_of_nonneg_right this a4.le
    have hG2 : 0 ≤ G k^2 := sq_nonneg _
    have h2 : G k^2*(a^4*a^4) ≤ G k^2*(a*a^4) := mul_le_mul_of_nonneg_left a44 hG2
    have e2 : a*(2*G k^2)*a^4=2*(G k^2*(a*a^4)) := by ring
    rw [e2]; rw [e] at h1; linarith
  have e3 : a*(4*(Real.sqrt W+1)*F^2+2*G k^2)=a*(4*(Real.sqrt W+1)*F^2)+a*(2*G k^2) := by ring
  show _ ≤ a*(4*(Real.sqrt W+1)*FS k^2+2*G k^2)
  rw [e3]
  exact add_le_add hfirst hsecond

section
open Tensor EulerSum Matrix

/-- **le:gr-shift, first bound, under the coarse input**: the bare periodic generator sum
`‖𝖩_jZ‖` is at most `‖𝖢_jZ‖` plus the cost of `gr_shift_first` with the layer bound. -/
theorem cper_le {ν : ℝ} (hν : 0<ν) :
    ∃ A ≥ 0,∀ (n M : ℕ) [NeZero M],0<n → ∀ {ε : ℝ} (hε : 0≤ε) (hs : 3*ε<ν^4) {j : ℕ}
      (Z : Ten (SlabCoord (Site n M)) j) {F δ : ℝ},0<δ →
      ‖Z‖+Real.sqrt n*‖cSum (energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs))ᵀ Z‖ ≤ F →
      ‖cSum (perGen ν n M) Z‖ ≤ F/Real.sqrt n+j*rootShiftC ν ε*F+j*(A*layerB ν ε n δ j F)+
        Real.sqrt j*Real.sqrt (F*(F/Real.sqrt n)) := by
  obtain ⟨A,hA,h⟩ := gr_shift_first hν
  refine ⟨A,hA,fun n M _ hn ε hε hs j Z F δ hδ hF => ?_⟩
  set B := cSum (energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs))ᵀ Z
  have h1 := h n M hn hε hs Z (m:=layerB ν ε n δ j F) (fun i l => layer_coarse' hν hε hs hn hδ Z hF i l)
  have hp : cSum (perDrift ν n M)ᵀ Z=cSum (perGen ν n M) Z := rfl
  rw [hp] at h1
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hZ : ‖Z‖ ≤ F := by have := mul_nonneg hsn.le (norm_nonneg B); linarith
  have hB : ‖B‖ ≤ F/Real.sqrt n := by
    rw [le_div_iff₀ hsn,mul_comm]; have := norm_nonneg Z; linarith
  have hc : 0 ≤ rootShiftC ν ε := by unfold rootShiftC; positivity
  have hj : (0:ℝ) ≤ j := Nat.cast_nonneg _
  have t1 : (j:ℝ)*rootShiftC ν ε*‖Z‖ ≤ j*rootShiftC ν ε*F := mul_le_mul_of_nonneg_left hZ (by positivity)
  have t2 : Real.sqrt j*Real.sqrt (‖Z‖*‖B‖) ≤ Real.sqrt j*Real.sqrt (F*(F/Real.sqrt n)) :=
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul hZ hB (norm_nonneg _) ((norm_nonneg _).trans hZ)))
      (Real.sqrt_nonneg _)
  have tri : ‖cSum (perGen ν n M) Z‖ ≤ ‖B‖+‖B-cSum (perGen ν n M) Z‖ := by
    have := norm_sub_le B (B-cSum (perGen ν n M) Z)
    rwa [sub_sub_cancel] at this
  linarith

/-- **The bound of `cper_le` is negligible** along a slab sequence, with `δ=n^{-1/8}`. -/
theorem negl_cper (hn : Tendsto nS atTop atTop) {ν : ℝ} (hν : 0<ν) {εS FS : ℕ → ℝ} (jS : ℕ → ℕ) {ℓ1 A : ℝ}
    (hℓ : 0 ≤ ℓ1) (hε0 : ∀ k,0 ≤ εS k) (hnε : ∀ k,(nS k:ℝ)*εS k^2 ≤ ℓ1) (hF0 : ∀ k,0 ≤ FS k)
    (hF : Coarse nS FS) (hj : Coarse nS (fun k => (jS k:ℝ))) :
    Negl nS (fun k => FS k/Real.sqrt (nS k)+jS k*rootShiftC ν (εS k)*FS k+
      jS k*(A*layerB ν (εS k) (nS k) ((nS k:ℝ)^(-(1/8:ℝ))) (jS k) (FS k))+
      Real.sqrt (jS k)*Real.sqrt (FS k*(FS k/Real.sqrt (nS k)))) := by
  set Cr := 3*(1/ν^2)/(2*ν)
  have hr : ∀ k,rootShiftC ν (εS k)=Cr*εS k := fun k => by unfold rootShiftC; simp only [Cr]; ring
  have p1 : Negl nS (fun k => FS k/Real.sqrt (nS k)) := by
    refine ((negl_rpow (nS:=nS) (1/2) (by norm_num)).mul_coarse hn hF).mono ?_
    filter_upwards [npos_eventually hn] with k hk
    have h0 : (0:ℝ) < nS k := by linarith
    rw [div_eq_mul_inv,mul_comm,Real.sqrt_eq_rpow,← Real.rpow_neg h0.le]
  have p2 : Negl nS (fun k => (jS k:ℝ)*rootShiftC ν (εS k)*FS k) := by
    refine ((negl_eps hn hℓ hnε).mul_coarse hn ((hj.mul hn (Coarse.const hn Cr)).mul hn hF)).mono
      (Eventually.of_forall fun k => le_of_eq ?_)
    rw [hr]; congr 1; ring
  have p3 : Negl nS (fun k => (jS k:ℝ)*(A*layerB ν (εS k) (nS k) ((nS k:ℝ)^(-(1/8:ℝ))) (jS k) (FS k))) := by
    refine ((negl_layerB hn hν jS hℓ hε0 hnε hF0 hF hj).mul_coarse hn (hj.mul hn (Coarse.const hn A))).mono
      (Eventually.of_forall fun k => le_of_eq ?_)
    congr 1; ring
  have p4 : Negl nS (fun k => Real.sqrt (jS k)*Real.sqrt (FS k*(FS k/Real.sqrt (nS k)))) := by
    refine ((negl_rpow (nS:=nS) (1/4) (by norm_num)).mul_coarse hn
      ((hj.add hn (Coarse.const hn 1)).mul hn hF)).mono ?_
    filter_upwards [npos_eventually hn] with k hk
    have h0 : (0:ℝ) < nS k := by linarith
    have hj0 : (0:ℝ) ≤ jS k := Nat.cast_nonneg _
    have hsj : Real.sqrt (jS k) ≤ (jS k:ℝ)+1 := by rw [Real.sqrt_le_left (by linarith)]; nlinarith
    have e : Real.sqrt (FS k*(FS k/Real.sqrt (nS k)))=FS k*(nS k:ℝ)^(-(1/4:ℝ)) := by
      rw [← mul_div_assoc,Real.sqrt_div' _ (Real.sqrt_nonneg _),Real.sqrt_mul_self (hF0 k),Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,
        ← Real.rpow_mul h0.le,div_eq_mul_inv,← Real.rpow_neg h0.le]
      norm_num
    rw [e,abs_of_nonneg (by have := hF0 k; positivity),abs_of_nonneg (by have := hF0 k; positivity)]
    have : 0 ≤ FS k*(nS k:ℝ)^(-(1/4:ℝ)) := by have := hF0 k; positivity
    calc Real.sqrt (jS k)*(FS k*(nS k:ℝ)^(-(1/4:ℝ))) ≤ ((jS k:ℝ)+1)*(FS k*(nS k:ℝ)^(-(1/4:ℝ))) :=
          mul_le_mul_of_nonneg_right hsj this
      _ = _ := by ring
  exact ((p1.add hn p2).add hn p3).add hn p4

end

end SlabHeat3D
