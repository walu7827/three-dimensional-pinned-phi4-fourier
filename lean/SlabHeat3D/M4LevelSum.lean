import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# M4: summing the level energies (end of le:gr-sum)

Paper, growing.tex, Lemma le:gr-sum:

> With `N_i=‖Z_i‖²` and `A_i=b_0⟨Z_i,Λ_{[j_i]}Z_i⟩`, and `δ_1=CT_*^{-1/6}`,
> `½N_i'+s_iN_i+(1-δ_1)A_i≤(1+δ_1)A_{i-1}+C1_{i=0}χ²+η_*`, `A_{-1}=0`,
> and consequently
> `sup_{r≤B_*}∑_iN_i(r)+∑_is_i∫_0^{B_*}N_i dr≤CB_*`,
> `∫_0^{B_*}N_m dr≤CB_*e^{-k^8}`.
> […] Summing with weights `[(1-δ_1)/(1+δ_1)]^i∈[½,1]` (as `mδ_1→0`) and
> integrating in time gives the last display.

`level_sum` is the weighted sum and the time integration; the `A_i` cancel
between neighbouring levels, the top one has a sign. `level_sum_bound` is
the display with the weights bounded below by `½`.
-/

namespace SlabHeat3D.FiniteMin
open Set intervalIntegral Finset

/-- The cancellation of the work between neighbouring levels. -/
theorem level_telescope (m : ℕ) (w A : ℕ → ℝ) {δ : ℝ} (hw : ∀ i,w (i+1)*(1+δ)=w i*(1-δ)) :
    ∑ i ∈ range (m+1),w i*((1+δ)*(if i=0 then 0 else A (i-1))-(1-δ)*A i)=-(w m*(1-δ)*A m) := by
  induction m with
  | zero => simp; ring
  | succ m ih =>
    rw [sum_range_succ,ih,if_neg (Nat.succ_ne_zero m),Nat.add_sub_cancel]
    linear_combination (A m)*hw m

/-- **The weighted level sum.** With `w_i=((1-δ)/(1+δ))^i`, the energy
inequalities of all levels give
`∑_iw_i(½N_i(r)+s_i∫_0^rN_i)≤C∫_0^rχ²+(m+1)ηr` on `[0,B]`. -/
theorem level_sum (m : ℕ) (N N' A : ℕ → ℝ → ℝ) (s : ℕ → ℝ) (χ : ℝ → ℝ) {δ C η B : ℝ}
    (hN : ∀ i r,HasDerivAt (N i) (N' i r) r) (hN0 : ∀ i,N i 0=0) (hA : ∀ i r,0 ≤ A i r)
    (hχ : Continuous χ) (hδ0 : 0 ≤ δ) (hδ1 : δ<1) (hη : 0 ≤ η)
    (hineq : ∀ i ≤ m,∀ r ∈ Icc 0 B,N' i r/2+s i*N i r+(1-δ)*A i r ≤
      (1+δ)*(if i=0 then 0 else A (i-1) r)+(if i=0 then C*χ r^2 else 0)+η) :
    ∀ r ∈ Icc 0 B,∑ i ∈ range (m+1),((1-δ)/(1+δ))^i*(N i r/2+s i*∫ u in (0)..r,N i u) ≤
      C*(∫ u in (0)..r,χ u^2)+(m+1)*η*r := by
  set w : ℕ → ℝ := fun i => ((1-δ)/(1+δ))^i with hwdef
  have hd : 0<1+δ := by linarith
  have w0 : ∀ i,0 ≤ w i := fun i => pow_nonneg (div_nonneg (by linarith) hd.le) _
  have w1 : ∀ i,w i ≤ 1 := fun i => pow_le_one₀ (div_nonneg (by linarith) hd.le)
    ((div_le_one hd).mpr (by linarith))
  have wstep : ∀ i,w (i+1)*(1+δ)=w i*(1-δ) := by
    intro i; simp only [hwdef,pow_succ]; field_simp
  have hNc : ∀ i,Continuous (N i) := fun i =>
    continuous_iff_continuousAt.mpr fun r => (hN i r).continuousAt
  -- the pointwise inequality for the derivative
  have pt : ∀ r ∈ Icc 0 B,∑ i ∈ range (m+1),w i*(N' i r/2+s i*N i r) ≤ C*χ r^2+(m+1)*η := by
    intro r hr
    have h1 : ∑ i ∈ range (m+1),w i*(N' i r/2+s i*N i r) ≤
        ∑ i ∈ range (m+1),w i*(((1+δ)*(if i=0 then 0 else A (i-1) r)-(1-δ)*A i r)+
          ((if i=0 then C*χ r^2 else 0)+η)) := by
      refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (w0 i)
      have := hineq i (Nat.lt_succ_iff.mp (mem_range.mp hi)) r hr
      linarith
    have h2 := level_telescope m w (fun i => A i r) wstep
    simp only [mul_add,sum_add_distrib] at h1
    rw [h2] at h1
    have h3 : ∑ i ∈ range (m+1),w i*(if i=0 then C*χ r^2 else 0)=C*χ r^2 := by
      rw [sum_eq_single 0 (fun b _ hb => by simp [hb]) (fun h => absurd (mem_range.mpr (Nat.succ_pos m)) h)]
      simp [hwdef]
    have h4 : ∑ i ∈ range (m+1),w i*η ≤ (m+1)*η := by
      calc ∑ i ∈ range (m+1),w i*η ≤ ∑ _i ∈ range (m+1),1*η :=
            sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (w1 i) hη
        _ = (m+1)*η := by simp
    have h5 : 0 ≤ w m*(1-δ)*A m r := mul_nonneg (mul_nonneg (w0 m) (by linarith)) (hA m r)
    beta_reduce at h1
    have e : ∑ i ∈ range (m+1),w i*(N' i r/2+s i*N i r)=
        ∑ i ∈ range (m+1),w i*(N' i r/2)+∑ i ∈ range (m+1),w i*(s i*N i r) := by
      simp only [mul_add,sum_add_distrib]
    rw [e]
    linarith
  -- integrate: `G` is antitone on `[0,B]`
  let G : ℝ → ℝ := fun r => ∑ i ∈ range (m+1),w i*(N i r/2+s i*∫ u in (0)..r,N i u)-
    (C*(∫ u in (0)..r,χ u^2)+(m+1)*η*r)
  have hG : ∀ r,HasDerivAt G (∑ i ∈ range (m+1),w i*(N' i r/2+s i*N i r)-(C*χ r^2+(m+1)*η)) r := by
    intro r
    have hs : ∀ i,HasDerivAt (fun r => w i*(N i r/2+s i*∫ u in (0)..r,N i u))
        (w i*(N' i r/2+s i*N i r)) r := fun i =>
      (((hN i r).div_const 2).add (((hNc i).integral_hasStrictDerivAt 0 r).hasDerivAt.const_mul (s i))).const_mul (w i)
    have hsum := HasDerivAt.sum (u:=range (m+1)) fun i _ => hs i
    have hχ2 : Continuous fun u => χ u^2 := hχ.pow 2
    have hc := ((hχ2.integral_hasStrictDerivAt 0 r).hasDerivAt.const_mul C).add
      ((hasDerivAt_id r).const_mul ((m+1:ℝ)*η))
    convert hsum.sub hc using 1
    · funext r; simp [G]
    · simp
  have anti : AntitoneOn G (Icc 0 B) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 B)
      (continuous_iff_continuousAt.mpr fun r => (hG r).continuousAt).continuousOn
      (fun r _ => (hG r).differentiableAt.differentiableWithinAt) fun r hr => ?_
    rw [interior_Icc] at hr
    rw [(hG r).deriv]
    linarith [pt r (Ioo_subset_Icc_self hr)]
  intro r hr
  have hB : (0:ℝ) ≤ B := hr.1.trans hr.2
  have h := anti ⟨le_refl 0,hB⟩ hr hr.1
  have e0 : G 0=0 := by simp [G,hN0]
  rw [e0] at h
  simp only [G] at h
  linarith

/-- **The display of le:gr-sum.** If moreover all weights are `≥½` and `N_i≥0`,
`∑_iN_i(r)+2∑_is_i∫_0^rN_i≤4(C∫_0^rχ²+(m+1)ηr)`. -/
theorem level_sum_bound (m : ℕ) (N N' A : ℕ → ℝ → ℝ) (s : ℕ → ℝ) (χ : ℝ → ℝ) {δ C η B : ℝ}
    (hN : ∀ i r,HasDerivAt (N i) (N' i r) r) (hN0 : ∀ i,N i 0=0) (hA : ∀ i r,0 ≤ A i r)
    (hNn : ∀ i r,0 ≤ N i r) (hs : ∀ i,0 ≤ s i)
    (hχ : Continuous χ) (hδ0 : 0 ≤ δ) (hδ1 : δ<1) (hη : 0 ≤ η)
    (hw : ∀ i ≤ m,1/2 ≤ ((1-δ)/(1+δ))^i)
    (hineq : ∀ i ≤ m,∀ r ∈ Icc 0 B,N' i r/2+s i*N i r+(1-δ)*A i r ≤
      (1+δ)*(if i=0 then 0 else A (i-1) r)+(if i=0 then C*χ r^2 else 0)+η) :
    ∀ r ∈ Icc 0 B,∑ i ∈ range (m+1),(N i r+2*s i*∫ u in (0)..r,N i u) ≤
      4*(C*(∫ u in (0)..r,χ u^2)+(m+1)*η*r) := by
  intro r hr
  have h := level_sum m N N' A s χ hN hN0 hA hχ hδ0 hδ1 hη hineq r hr
  have hI : ∀ i,0 ≤ ∫ u in (0)..r,N i u := fun i =>
    intervalIntegral.integral_nonneg hr.1 fun u _ => hNn i u
  have h' : ∑ i ∈ range (m+1),(1/2)*(N i r/2+s i*∫ u in (0)..r,N i u) ≤
      ∑ i ∈ range (m+1),((1-δ)/(1+δ))^i*(N i r/2+s i*∫ u in (0)..r,N i u) :=
    sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hw i (Nat.lt_succ_iff.mp (mem_range.mp hi)))
      (add_nonneg (div_nonneg (hNn i r) (by norm_num)) (mul_nonneg (hs i) (hI i)))
  have e : ∑ i ∈ range (m+1),(N i r+2*s i*∫ u in (0)..r,N i u)=
      4*∑ i ∈ range (m+1),(1/2)*(N i r/2+s i*∫ u in (0)..r,N i u) := by
    rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
  rw [e]; linarith

end SlabHeat3D.FiniteMin
