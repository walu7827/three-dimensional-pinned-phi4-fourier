import SlabHeat3D.M4TopAt
import SlabHeat3D.M4TopRate
import SlabHeat3D.M4TopInt
import SlabHeat3D.M4GrWeakSeq

/-!
# M4: read-back item 5 along the sequence

technical.tex: "For unit input the last uncancelled rise costs `Ck\exp(C(k+1)^5-k^8/2)`."
`toprise_seq`: along the sequence of the test (`ν=1`), for every weight `c\ge0` and every
bound `ρ\le e^{C_d(m+3)^4}` of the diagonal estimate at the grade of the last rise, the integrated
last rise is at most `e_5(k)(‖x‖_-+‖Π_W𝒦^*x‖_-)` with `e_5` `ExpSmall`, uniformly in the
normalized quadratic `C` and in the test. Inputs: `toprise_at`, `grWeak_seq`, `top_int_seq`
(`\|Z\|\le\|\sqrt{j!}Z\|`), `toprise_rate`.
-/

namespace SlabHeat3D
open Filter Topology Finset Set Matrix Tensor FiniteMin MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 16000000 in
/-- **Read-back item 5 along the sequence.** -/
theorem toprise_seq (nS MS : ℕ → ℕ) [∀ k,NeZero (MS k)] (εS : ℕ → ℝ)
    (hn : Tendsto nS atTop atTop) {aM : ℝ} (haM : 0<aM) (hM : ∀ k,aM*(nS k:ℝ) ≤ MS k)
    (hε0 : ∀ k,0 ≤ εS k) (hs : ∀ k,3*εS k<(1:ℝ)^4) (hε : Tendsto εS atTop (𝓝 0)) {ℓ : ℝ} (hℓ : 0<ℓ)
    (hnε : Tendsto (fun k => (nS k:ℝ)*εS k^2) atTop (𝓝 ℓ))
    {C0 : ℝ} (hC0 : 0 ≤ C0) (hco : Coarse nS (fun k => Tst (nS k)^C0))
    (ι : ℕ → Type) [hι : ∀ k,Fintype (ι k)] (a τ : ∀ k,ι k → ℝ) (z : ∀ k,ι k → ℤ × ℤ)
    (hdat : ∀ᶠ k in atTop,TstarProps 1 C0 (nS k) (a k) (τ k) (z k)) {c : ℝ} (hc : 0 ≤ c) {Cd : ℝ} (hCd : 0 ≤ Cd) :
    ∃ e5 : ℕ → ℝ,ExpSmall nS e5 ∧ ∀ᶠ k in atTop,
      ∀ C : Matrix (SlabCoord (Site (nS k) (MS k))) (SlabCoord (Site (nS k) (MS k))) ℝ,
      SlotSymmetric (matSlot C) → ‖(WithLp.toLp 2 (matSlot C) : Ten (SlabCoord (Site (nS k) (MS k))) 2)‖=1 →
      ∀ (Eg : ∀ j,symmetricTensors (SlabCoord (Site (nS k) (MS k))) (2*j+1+1) ≃ₗ[ℂ]
          symmetricTensors (SlabCoord (Site (nS k) (MS k))) (2*j+1+1))
        {ρ : ℝ} {O' : symmetricTensors (SlabCoord (Site (nS k) (MS k))) (2*(mTest (nS k)+2)+1+1) →ₗ[ℂ]
          (Phase (nS k) (MS k) → ℂ)} {Q'},
      DiagonalGradeEstimate (hartreeEnergyRoot (nS k) (MS k) one_pos zero_le_one (hε0 k) (hs k)) 1 1 (εS k) ρ O'
        (Eg (mTest (nS k)+2)) Q' → 0 ≤ εS k*ρ → εS k*ρ ≤ 1/2 → ρ ≤ Real.exp (Cd*((mTest (nS k)+3:ℕ):ℝ)^4) →
      ∀ (x : gibbsPolynomialSpace (n:=nS k) (M:=MS k) one_pos zero_le_one (hε0 k) (2*(mStar (nS k)+1)))
        (h : ∀ j,SlotArray (SlabCoord (Site (nS k) (MS k))) (2*j+2)) (_ : ∀ j,SlotSymmetric (h j))
        (_ : ∀ j (hj : j ≤ mStar (nS k)),
          (slotObservable one_pos zero_le_one (hε0 k) (hartreeEnergyRoot (nS k) (MS k) one_pos zero_le_one (hε0 k) (hs k))
            (h j)).val=((grV (n:=nS k) (M:=MS k) one_pos zero_le_one (hε0 k) (mStar (nS k)) ⟨j+1,by omega⟩ x :
              gibbsPolynomialSpace (n:=nS k) (M:=MS k) one_pos zero_le_one (hε0 k) (2*(mStar (nS k)+1))) :
                MeasureTheory.Lp ℝ 2 (gibbs (nS k) (MS k) 1 1 (εS k)))),
      ∫ r in (0)..testB (nS k),|riseRd (ε:=εS k) Eg (hartreeEnergyRoot (nS k) (MS k) one_pos zero_le_one (hε0 k) (hs k))⁻¹
          (fun i => (zTTr (hε0 k) (hs k) ((nS k:ℝ)*εS k^2) (Tst (nS k)^C0) (scTest (nS k)) (a k) (τ k) (z k)
            (testChi (testB (nS k))) C (Pstar (nS k)) i r).ofLp) h (mTest (nS k))| ≤
        e5 k*(‖lamInvV (n:=nS k) (M:=MS k) one_pos zero_le_one (hε0 k) (mStar (nS k)) c x‖+
          ‖lamInvV (n:=nS k) (M:=MS k) one_pos zero_le_one (hε0 k) (mStar (nS k)) c
            (projW (n:=nS k) (M:=MS k) one_pos zero_le_one (hε0 k) (mStar (nS k))
              (ContinuousLinearMap.adjoint (kgV (n:=nS k) (M:=MS k) one_pos zero_le_one (hε0 k) (mStar (nS k)+1)) x))‖) := by
  classical
  obtain ⟨ℓ1,hℓ1⟩ := hnε.bddAbove_range
  have hnε1 : ∀ k,(nS k:ℝ)*εS k^2 ≤ ℓ1 := fun k => hℓ1 ⟨k,rfl⟩
  have hℓ10 : 0 ≤ ℓ1 := (by positivity : (0:ℝ) ≤ (nS 0:ℝ)*εS 0^2).trans (hnε1 0)
  obtain ⟨Cw,hCw,hW⟩ := grWeak_seq one_pos nS MS εS hn haM hM hε0 hs hε hnε
  obtain ⟨D,hD0,hI⟩ := top_int_seq one_pos nS MS εS hn haM hM hε0 hs hε hℓ hnε hC0 hco ι a τ z hdat
  refine ⟨_,toprise_rate hn εS hε0 hℓ10 hnε1 hc hCw hCd hD0,?_⟩
  filter_upwards [hW,hI] with k hWk hIk
  intro C hCs hC1 Eg ρ O' Q' hD hερ0 hερ hρ x h hh exc
  have hdR := hWk x h hh exc
  have hI0 := hIk (WithLp.toLp 2 (matSlot C)) hCs hC1
  have hB0 : 0 ≤ testB (nS k) := by linarith [one_le_testB (nS k)]
  have hzI : ∫ u in (0)..testB (nS k),‖zTTr (hε0 k) (hs k) ((nS k:ℝ)*εS k^2) (Tst (nS k)^C0) (scTest (nS k)) (a k)
      (τ k) (z k) (testChi (testB (nS k))) C (Pstar (nS k)) (mTest (nS k)) u‖ ≤
      D*(1+(cutDegree (nS k):ℝ))^2*Real.exp (-((cutDegree (nS k):ℝ)^8/2)) := by
    refine le_trans (intervalIntegral.integral_mono_on hB0
      ((zTTr_cont (hε0 k) (hs k) _ _ _ _ _ _ (testChi_cont _) C _ _).norm.intervalIntegrable _ _)
      ((continuous_const.smul (slabSum_cont one_pos (hε0 k) (hs k) _ _ _ _ _ _ (testChi_cont _) _ _ _)).norm.intervalIntegrable _ _)
      fun u _ => ?_) hI0
    show _ ≤ ‖facW (mTest (nS k)) • zTTr (hε0 k) (hs k) ((nS k:ℝ)*εS k^2) (Tst (nS k)^C0) (scTest (nS k)) (a k)
      (τ k) (z k) (testChi (testB (nS k))) C (Pstar (nS k)) (mTest (nS k)) u‖
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (facW_pos _)]
    exact le_mul_of_one_le_left (norm_nonneg _) (one_le_facW _)
  have hT := toprise_at (hε0 k) (hs k) ((nS k:ℝ)*εS k^2) (Tst (nS k)^C0) (scTest (nS k)) (a k) (τ k) (z k)
    (testChi (testB (nS k))) C (testChi_cont _) (Pstar (nS k)) (mStar (nS k)) (mTest (nS k))
    (by have := mTest_le (nS k); omega) hc hB0 Eg hD hερ0 hερ x h hh exc (by positivity) hdR hzI
  refine hT.trans ?_
  have hS0 : 0 ≤ ‖lamInvV (n:=nS k) (M:=MS k) one_pos zero_le_one (hε0 k) (mStar (nS k)) c x‖+
      ‖lamInvV (n:=nS k) (M:=MS k) one_pos zero_le_one (hε0 k) (mStar (nS k)) c
        (projW (n:=nS k) (M:=MS k) one_pos zero_le_one (hε0 k) (mStar (nS k))
          (ContinuousLinearMap.adjoint (kgV (n:=nS k) (M:=MS k) one_pos zero_le_one (hε0 k) (mStar (nS k)+1)) x))‖ :=
    by positivity
  refine mul_le_mul_of_nonneg_right ?_ hS0
  have hρ' : εS k*ρ ≤ εS k*Real.exp (Cd*((mTest (nS k)+3:ℕ):ℝ)^4) := mul_le_mul_of_nonneg_left hρ (hε0 k)
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  refine add_le_add le_rfl ?_
  refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  exact mul_le_mul_of_nonneg_left hρ' (by positivity)

end
end SlabHeat3D
