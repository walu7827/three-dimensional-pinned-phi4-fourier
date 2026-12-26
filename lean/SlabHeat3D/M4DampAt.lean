import SlabHeat3D.M4DampSum
import SlabHeat3D.M4ResSplit
import SlabHeat3D.M4ZPol
import SlabHeat3D.M4DampSeq2

/-!
# M4: read-back item 4, integrated, and along the sequence

`damp_at`: summing `damp_read_le` over the levels `i\le m'` and integrating over the slab,
`\int_0^B\sum_i|S_i|\le3I_0‖x‖_-` whenever
`\int_0^B\sum_ie^{c(i+2)}|s_i|‖\sqrt{j!}Z_i‖\le I_0` and `ερ_{i+1}\le1/2`.
`damp_item_seq`: with `I_0=e_D(k)` from `damp_seq` (`G=` the normalized quadratic), along the
sequence of the test.
-/

namespace SlabHeat3D
open Filter Topology Finset Set Matrix Tensor FiniteMin MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false

section At
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "Ph" => Phase n M
variable {ε : ℝ} (hε : 0≤ε) (hs : 3*ε<(1:ℝ)^4)
local notation "U" => hartreeEnergyRoot n M one_pos zero_le_one hε hs
local notation "H" => MeasureTheory.Lp ℝ 2 (gibbs n M 1 1 ε)
local notation "PS" => gibbsPolynomialSpace (n:=n) (M:=M) one_pos zero_le_one hε
local notation "GR" => grV (n:=n) (M:=M) one_pos zero_le_one hε
local notation "LAMI" => lamInvV (n:=n) (M:=M) one_pos zero_le_one hε
local notation "O" => slotObservable one_pos zero_le_one hε

set_option maxHeartbeats 8000000 in
/-- **Read-back item 4, integrated over the slab.** -/
theorem damp_at (b0 Hh : ℝ) (sc : ℕ → ℝ) {ι : Type*} [Fintype ι] (a τ : ι → ℝ) (z : ι → ℤ × ℤ)
    (χ : ℝ → ℝ) (C : Matrix J J ℝ) (hχ : Continuous χ) (P : ℕ) (m mm : ℕ) (hmm : mm+1 ≤ m) (c : ℝ)
    {B : ℝ} (hB : 0 ≤ B) (rg : ℕ → ℝ) (Og : ∀ k,symmetricTensors J (2*k+1+1) →ₗ[ℂ] (Ph → ℂ))
    (Eg : ∀ k,symmetricTensors J (2*k+1+1) ≃ₗ[ℂ] symmetricTensors J (2*k+1+1))
    (Qg : ∀ k,symmetricTensors J (2*k+1+1) →ₗ[ℂ] symmetricTensors J (2*k+1+1))
    (hD : ∀ k,k ≤ mm+1 → DiagonalGradeEstimate (U) 1 1 ε (rg k) (Og k) (Eg k) (Qg k))
    (hr0 : ∀ k,0 ≤ ε*rg k) (hr : ∀ k,ε*rg k ≤ 1/2)
    (x : PS (2*(m+1))) (h : ∀ k,SlotArray J (2*k+2)) (hh : ∀ k,SlotSymmetric (h k))
    (exc : ∀ k (hk : k ≤ m),(O (U) (h k)).val=((GR m ⟨k+1,by omega⟩ x : PS (2*(m+1))) : H))
    {I0 : ℝ} (hI : ∫ r in (0)..B,∑ i ∈ range (mm+1),Real.exp (c*((i+2:ℕ):ℝ))*
      (|sc i| * ‖facW i • zTTr hε hs b0 Hh sc a τ z χ C P i r‖) ≤ I0) :
    ∫ r in (0)..B,∑ i ∈ range (mm+1),|lvS hε hs b0 Hh sc a τ z χ C hχ P r Eg h i| ≤ 3*I0*‖LAMI m c x‖ := by
  have hL0 : 0 ≤ ‖LAMI m c x‖ := norm_nonneg _
  have hpt : ∀ r,∑ i ∈ range (mm+1),|lvS hε hs b0 Hh sc a τ z χ C hχ P r Eg h i| ≤
      3*‖LAMI m c x‖*∑ i ∈ range (mm+1),Real.exp (c*((i+2:ℕ):ℝ))*
        (|sc i| * ‖facW i • zTTr hε hs b0 Hh sc a τ z χ C P i r‖) := by
    intro r
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    have hi' : i+1 ≤ m := by have := Finset.mem_range.1 hi; omega
    have hd := damp_read_le hε hs b0 Hh sc a τ z χ C hχ P r m i hi' c (rg (i+1)) (hD (i+1) (by have := Finset.mem_range.1 hi; omega)) (hr0 _) (hr _)
      x (h (i+1)) (hh _) (exc (i+1) hi')
    refine (show |lvS hε hs b0 Hh sc a τ z χ C hχ P r Eg h i| ≤ _ from hd).trans ?_
    have h2 : Real.sqrt 2*(1+ε*rg (i+1)) ≤ 3 := by
      have : Real.sqrt 2 ≤ 2 := by
        rw [Real.sqrt_le_left (by norm_num)]; norm_num
      nlinarith [hr (i+1),hr0 (i+1),Real.sqrt_nonneg 2]
    have hA : 0 ≤ Real.exp (c*((i+2:ℕ):ℝ))*‖LAMI m c x‖*(|sc i| * ‖facW i • zTTr hε hs b0 Hh sc a τ z χ C P i r‖) := by
      positivity
    calc Real.sqrt 2*(1+ε*rg (i+1))*(Real.exp (c*((i+2:ℕ):ℝ))*‖LAMI m c x‖)*
          (|sc i| * ‖facW i • zTTr hε hs b0 Hh sc a τ z χ C P i r‖)
        = (Real.sqrt 2*(1+ε*rg (i+1)))*(Real.exp (c*((i+2:ℕ):ℝ))*‖LAMI m c x‖*
          (|sc i| * ‖facW i • zTTr hε hs b0 Hh sc a τ z χ C P i r‖)) := by ring
      _ ≤ 3*(Real.exp (c*((i+2:ℕ):ℝ))*‖LAMI m c x‖*(|sc i| * ‖facW i • zTTr hε hs b0 Hh sc a τ z χ C P i r‖)) :=
          mul_le_mul_of_nonneg_right h2 hA
      _ = _ := by ring
  have hRc : Continuous fun r => 3*‖LAMI m c x‖*∑ i ∈ range (mm+1),Real.exp (c*((i+2:ℕ):ℝ))*
      (|sc i| * ‖facW i • zTTr hε hs b0 Hh sc a τ z χ C P i r‖) :=
    continuous_const.mul (continuous_finset_sum _ fun i _ => continuous_const.mul (continuous_const.mul
      ((continuous_const.smul (zTTr_cont hε hs b0 Hh sc a τ z hχ C P i)).norm)))
  have hI00 : 0 ≤ I0 := le_trans (intervalIntegral.integral_nonneg hB fun u _ =>
    Finset.sum_nonneg fun i _ => by positivity) hI
  by_cases hint : IntervalIntegrable (fun r => ∑ i ∈ range (mm+1),|lvS hε hs b0 Hh sc a τ z χ C hχ P r Eg h i|) volume 0 B
  · refine (intervalIntegral.integral_mono_on hB hint (hRc.intervalIntegrable _ _) fun r _ => hpt r).trans ?_
    rw [intervalIntegral.integral_const_mul]
    calc 3*‖LAMI m c x‖*(∫ r in (0)..B,∑ i ∈ range (mm+1),Real.exp (c*((i+2:ℕ):ℝ))*
          (|sc i| * ‖facW i • zTTr hε hs b0 Hh sc a τ z χ C P i r‖)) ≤ 3*‖LAMI m c x‖*I0 :=
          mul_le_mul_of_nonneg_left hI (by positivity)
      _ = _ := by ring
  · rw [intervalIntegral.integral_undef hint]; positivity

end At

set_option maxHeartbeats 16000000 in
/-- **Read-back item 4 along the sequence.** -/
theorem damp_item_seq (nS MS : ℕ → ℕ) [∀ k,NeZero (MS k)] (εS : ℕ → ℝ)
    (hn : Tendsto nS atTop atTop) {aM : ℝ} (haM : 0<aM) (hM : ∀ k,aM*(nS k:ℝ) ≤ MS k)
    (hε0 : ∀ k,0 ≤ εS k) (hs : ∀ k,3*εS k<(1:ℝ)^4) (hε : Tendsto εS atTop (𝓝 0)) {ℓ : ℝ} (hℓ : 0<ℓ)
    (hnε : Tendsto (fun k => (nS k:ℝ)*εS k^2) atTop (𝓝 ℓ))
    {C0 : ℝ} (hC0 : 0 ≤ C0) (hco : Coarse nS (fun k => Tst (nS k)^C0))
    (ι : ℕ → Type) [hι : ∀ k,Fintype (ι k)] (a τ : ∀ k,ι k → ℝ) (z : ∀ k,ι k → ℤ × ℤ)
    (hdat : ∀ᶠ k in atTop,TstarProps 1 C0 (nS k) (a k) (τ k) (z k)) :
    ∃ c2 : ℝ,0<c2 ∧ ∀ c : ℝ,0 ≤ c → c<c2 → ∃ e4 : ℕ → ℝ,ExpSmall nS e4 ∧ ∀ᶠ k in atTop,
      ∀ C : Matrix (SlabCoord (Site (nS k) (MS k))) (SlabCoord (Site (nS k) (MS k))) ℝ,
      (hχ : Continuous (testChi (testB (nS k)))) →
      SlotSymmetric (matSlot C) → ‖(WithLp.toLp 2 (matSlot C) : Ten (SlabCoord (Site (nS k) (MS k))) 2)‖=1 →
      ∀ (rg : ℕ → ℝ) (Og : ∀ j,symmetricTensors (SlabCoord (Site (nS k) (MS k))) (2*j+1+1) →ₗ[ℂ] (Phase (nS k) (MS k) → ℂ))
        (Eg : ∀ j,symmetricTensors (SlabCoord (Site (nS k) (MS k))) (2*j+1+1) ≃ₗ[ℂ]
          symmetricTensors (SlabCoord (Site (nS k) (MS k))) (2*j+1+1))
        (Qg : ∀ j,symmetricTensors (SlabCoord (Site (nS k) (MS k))) (2*j+1+1) →ₗ[ℂ]
          symmetricTensors (SlabCoord (Site (nS k) (MS k))) (2*j+1+1)),
      (∀ j,j ≤ mTest (nS k)+3 → DiagonalGradeEstimate (hartreeEnergyRoot (nS k) (MS k) one_pos zero_le_one (hε0 k) (hs k)) 1 1 (εS k)
        (rg j) (Og j) (Eg j) (Qg j)) → (∀ j,0 ≤ εS k*rg j) → (∀ j,εS k*rg j ≤ 1/2) →
      ∀ (x : gibbsPolynomialSpace (n:=nS k) (M:=MS k) one_pos zero_le_one (hε0 k) (2*(mStar (nS k)+1)))
        (h : ∀ j,SlotArray (SlabCoord (Site (nS k) (MS k))) (2*j+2)) (_ : ∀ j,SlotSymmetric (h j))
        (_ : ∀ j (hj : j ≤ mStar (nS k)),
          (slotObservable one_pos zero_le_one (hε0 k) (hartreeEnergyRoot (nS k) (MS k) one_pos zero_le_one (hε0 k) (hs k))
            (h j)).val=((grV (n:=nS k) (M:=MS k) one_pos zero_le_one (hε0 k) (mStar (nS k)) ⟨j+1,by omega⟩ x :
              gibbsPolynomialSpace (n:=nS k) (M:=MS k) one_pos zero_le_one (hε0 k) (2*(mStar (nS k)+1))) :
                MeasureTheory.Lp ℝ 2 (gibbs (nS k) (MS k) 1 1 (εS k)))),
      ∫ r in (0)..testB (nS k),∑ i ∈ range (mTest (nS k)+1),|lvS (hε0 k) (hs k) ((nS k:ℝ)*εS k^2) (Tst (nS k)^C0)
          (scTest (nS k)) (a k) (τ k) (z k) (testChi (testB (nS k))) C hχ (Pstar (nS k)) r Eg h i| ≤
        e4 k*‖lamInvV (n:=nS k) (M:=MS k) one_pos zero_le_one (hε0 k) (mStar (nS k)) c x‖ := by
  obtain ⟨c2,hc2,hD2⟩ := damp_seq one_pos nS MS εS hn haM hM hε0 hs hε hℓ hnε hC0 hco ι a τ z hdat
  refine ⟨c2,hc2,fun c hc hcc => ?_⟩
  obtain ⟨eD,heD,hev⟩ := hD2 c hc hcc
  refine ⟨fun k => 3*eD k,?_,?_⟩
  · exact heD.const_mul hn 3
  filter_upwards [hev] with k hk
  intro C hχ hCs hC1 rg Og Eg Qg hD hr0 hr x h hh exc
  have hB0 : 0 ≤ testB (nS k) := by linarith [one_le_testB (nS k)]
  have := damp_at (hε0 k) (hs k) ((nS k:ℝ)*εS k^2) (Tst (nS k)^C0) (scTest (nS k)) (a k) (τ k) (z k)
    (testChi (testB (nS k))) C hχ (Pstar (nS k)) (mStar (nS k)) (mTest (nS k))
    (by have := mTest_le (nS k); omega) c hB0 rg Og Eg Qg (fun j hj => hD j (by omega)) hr0 hr x h hh exc (hk _ hCs hC1)
  exact this
end
end SlabHeat3D
