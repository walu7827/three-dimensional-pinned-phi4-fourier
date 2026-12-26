import SlabHeat3D.M4TopAt
import SlabHeat3D.M4TopRate
import SlabHeat3D.M4TopInt
import SlabHeat3D.M4GrWeakSeq
import SlabHeat3D.M4LayerNegl
import SlabHeat3D.M4DiagSeq
import SlabHeat3D.M4Eta1

/-!
# M4: the last uncancelled rise along the sequence

Read-back, the last term of `residual_abs_le`: technical.tex "the last uncancelled rise costs
`Ck\exp(C(k+1)^5-k^8/2)`". Along the test sequence,
`∫_0^{B_*}|\mathrm{rise}_m|\le e_k(‖x‖_-+‖Π_W𝒦^*x‖_-)` with `e` exponentially small (`top_rise_seq`).
Per slab this is `toprise_at` (`top_rise`, `norm_le_lamI`, `grV_le_lamI`); its inputs along the sequence:
* le:gr-weak at the grade `m+2`, `d(h_{m+2})\le(‖x‖+‖Π_W𝒦^*x‖)n^{-1/2}e^{C_w(k+1)^5}` (`grWeak_seq`);
* the top level of gr-sum, `∫‖Z_m‖\le∫‖w_mZ_m‖\le D(1+k)^2e^{-k^8/2}` (`top_int_seq`, `w_m\ge1`);
* the diagonal error `ερ` with `ρ\le e^{C_d(m+3)^4}` against `ε\le Cn^{-1/2}` (`negl_eps`).
The rate is `toprise_rate`.
-/

namespace SlabHeat3D
open Filter Topology Finset Set MeasureTheory FiniteMin Matrix Tensor
open scoped BigOperators Matrix InnerProductSpace
noncomputable section
set_option backward.isDefEq.respectTransparency false

section slab
variable {n M : ℕ} [NeZero M]
variable {ε : ℝ} (hε : 0≤ε) (hs : 3*ε<(1:ℝ)^4)

/-- The top level is at most its rescaled form: `∫‖Z_m‖\le∫‖w_mZ_m‖`. -/
theorem int_slab_le_scSum (b0 H : ℝ) (sc : ℕ → ℝ) {ι : Type*} [Fintype ι] (a τ : ι → ℝ) (z : ι → ℤ × ℤ)
    (χ : ℝ → ℝ) (S0 : Ten (SlabCoord (Site n M)) 4) (P i : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    ∫ u in (0)..B,‖slabSum one_pos hε hs b0 H sc a τ z χ S0 P i u‖ ≤
      ∫ u in (0)..B,‖scSum one_pos hε hs b0 H sc a τ z χ S0 P i u‖ := by
  have e : (fun u => ‖scSum one_pos hε hs b0 H sc a τ z χ S0 P i u‖)=
      fun u => facW i*‖slabSum one_pos hε hs b0 H sc a τ z χ S0 P i u‖ := by
    funext u; unfold scSum; rw [norm_smul,Real.norm_of_nonneg (facW_pos i).le]
  rw [e,intervalIntegral.integral_const_mul]
  exact le_mul_of_one_le_left (intervalIntegral.integral_nonneg hB fun _ _ => norm_nonneg _) (one_le_facW i)

end slab

set_option maxHeartbeats 16000000 in
/-- **The last uncancelled rise along the sequence.** -/
theorem top_rise_seq (nS MS : ℕ → ℕ) [∀ k,NeZero (MS k)] (εS : ℕ → ℝ)
    (hn : Tendsto nS atTop atTop) {aM : ℝ} (haM : 0<aM) (hM : ∀ k,aM*(nS k:ℝ) ≤ MS k)
    (hε0 : ∀ k,0 ≤ εS k) (hs : ∀ k,3*εS k<(1:ℝ)^4) (hε : Tendsto εS atTop (𝓝 0)) {ℓ : ℝ} (hℓ : 0<ℓ)
    (hnε : Tendsto (fun k => (nS k:ℝ)*εS k^2) atTop (𝓝 ℓ))
    {C0 : ℝ} (hC0 : 0 ≤ C0) (hco : Coarse nS (fun k => Tst (nS k)^C0))
    (ι : ℕ → Type) [hι : ∀ k,Fintype (ι k)] (a τ : ∀ k,ι k → ℝ) (z : ∀ k,ι k → ℤ × ℤ)
    (hdat : ∀ᶠ k in atTop,TstarProps 1 C0 (nS k) (a k) (τ k) (z k)) {Cd : ℝ} (hCd : 0 ≤ Cd)
    {c : ℝ} (hc : 0 ≤ c) :
    ∃ e : ℕ → ℝ,ExpSmall nS e ∧ ∀ᶠ k in atTop,
      ∀ C : Matrix (SlabCoord (Site (nS k) (MS k))) (SlabCoord (Site (nS k) (MS k))) ℝ,
      (hχ : Continuous (testChi (testB (nS k)))) →
      SlotSymmetric (matSlot C) → ‖(WithLp.toLp 2 (matSlot C) : Ten (SlabCoord (Site (nS k) (MS k))) 2)‖=1 →
      ∀ (rg : ℕ → ℝ) (Og : ∀ j,symmetricTensors (SlabCoord (Site (nS k) (MS k))) (2*j+1+1) →ₗ[ℂ] (Phase (nS k) (MS k) → ℂ))
        (Eg : ∀ j,symmetricTensors (SlabCoord (Site (nS k) (MS k))) (2*j+1+1) ≃ₗ[ℂ]
          symmetricTensors (SlabCoord (Site (nS k) (MS k))) (2*j+1+1))
        (Qg : ∀ j,symmetricTensors (SlabCoord (Site (nS k) (MS k))) (2*j+1+1) →ₗ[ℂ]
          symmetricTensors (SlabCoord (Site (nS k) (MS k))) (2*j+1+1)),
      (∀ j,j ≤ mTest (nS k)+3 → DiagonalGradeEstimate (hartreeEnergyRoot (nS k) (MS k) one_pos zero_le_one (hε0 k) (hs k)) 1 1 (εS k)
        (rg j) (Og j) (Eg j) (Qg j)) →
      (∀ j,0 ≤ rg j) → (∀ j,rg j ≤ Real.exp (Cd*((mTest (nS k)+3:ℕ):ℝ)^4)) →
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
        e k*(‖lamInvV (n:=nS k) (M:=MS k) one_pos zero_le_one (hε0 k) (mStar (nS k)) c x‖+
          ‖lamInvV (n:=nS k) (M:=MS k) one_pos zero_le_one (hε0 k) (mStar (nS k)) c
            (projW (n:=nS k) (M:=MS k) one_pos zero_le_one (hε0 k) (mStar (nS k))
              (ContinuousLinearMap.adjoint (kgV (n:=nS k) (M:=MS k) one_pos zero_le_one (hε0 k) (mStar (nS k)+1)) x))‖) := by
  classical
  obtain ⟨ℓ1,hℓ1⟩ := hnε.bddAbove_range
  have hnε1 : ∀ k,(nS k:ℝ)*εS k^2 ≤ ℓ1 := fun k => hℓ1 ⟨k,rfl⟩
  have hℓ10 : 0 ≤ ℓ1 := le_trans (by have := hε0 0; positivity) (hnε1 0)
  obtain ⟨Cw,hCw,hwev⟩ := grWeak_seq one_pos nS MS εS hn haM hM hε0 hs hε hnε
  obtain ⟨D,hD,hIev⟩ := top_int_seq one_pos nS MS εS hn haM hM hε0 hs hε hℓ hnε hC0 hco ι a τ z hdat
  set ρm : ℕ → ℝ := fun k => Real.exp (Cd*((mTest (nS k)+3:ℕ):ℝ)^4) with hρmd
  have cρ : Coarse nS ρm := (coarse_mStar_exp nS hn hCd).mono (Eventually.of_forall fun k => by
      rw [abs_of_pos (Real.exp_pos _),abs_of_pos (Real.exp_pos _)]
      refine EulerSum.exp_mono_le hCd le_rfl (Nat.cast_nonneg _) ?_
      have := mTest_le (nS k); push_cast; exact_mod_cast (by omega : mTest (nS k)+3 ≤ mStar (nS k)+1))
  have hεN : Negl nS εS := negl_eps hn hℓ10 hnε1
  have e3 : ∀ᶠ k in atTop,εS k*ρm k ≤ 1/2 :=
    ((hεN.mul_coarse hn cρ).tendsto hn).eventually (Iic_mem_nhds (by norm_num))
  refine ⟨_,toprise_rate hn εS hε0 hℓ10 hnε1 hc hCw hCd hD,?_⟩
  filter_upwards [hwev,hIev,e3] with k hwk hIk hερ
  intro C hχ hCs hC1 rg Og Eg Qg hDg hrg0 hrgle x h hh exc
  have hmm : mTest (nS k)+4 ≤ mStar (nS k)+1 := by have := mTest_le (nS k); omega
  have hB : 0 ≤ testB (nS k) := le_trans zero_le_one (one_le_testB _)
  have hρ := hrgle (mTest (nS k)+2)
  have hερ0 : 0 ≤ εS k*rg (mTest (nS k)+2) := mul_nonneg (hε0 k) (hrg0 _)
  have hερ1 : εS k*rg (mTest (nS k)+2) ≤ 1/2 := le_trans (mul_le_mul_of_nonneg_left hρ (hε0 k)) hερ
  have hI := (int_slab_le_scSum (hε0 k) (hs k) _ _ _ _ _ _ _ _ _ _ hB).trans
    (hIk (WithLp.toLp 2 (matSlot C)) hCs hC1)
  have hdR := hwk x h hh exc
  have key := toprise_at (hε0 k) (hs k) ((nS k:ℝ)*εS k^2) (Tst (nS k)^C0) (scTest (nS k)) (a k) (τ k) (z k)
    (testChi (testB (nS k))) C hχ (Pstar (nS k)) (mStar (nS k)) (mTest (nS k)) hmm hc hB Eg
    (hDg (mTest (nS k)+2) (by omega)) hερ0 hερ1 x h hh exc
    (by have := Real.exp_pos (Cw*((cutDegree (nS k):ℝ)+1)^5); positivity) hdR hI
  refine key.trans ?_
  have hL0 : 0 ≤ ‖lamInvV (n:=nS k) (M:=MS k) one_pos zero_le_one (hε0 k) (mStar (nS k)) c x‖+
      ‖lamInvV (n:=nS k) (M:=MS k) one_pos zero_le_one (hε0 k) (mStar (nS k)) c
        (projW (n:=nS k) (M:=MS k) one_pos zero_le_one (hε0 k) (mStar (nS k))
          (ContinuousLinearMap.adjoint (kgV (n:=nS k) (M:=MS k) one_pos zero_le_one (hε0 k) (mStar (nS k)+1)) x))‖ := by
    positivity
  have hI0 : 0 ≤ D*(1+(cutDegree (nS k):ℝ))^2*Real.exp (-((cutDegree (nS k):ℝ)^8/2)) := by positivity
  have hR0 : 0 ≤ raiseCost 1 (2*mTest (nS k)+3) := Real.sqrt_nonneg _
  have hε' := hε0 k
  refine mul_le_mul_of_nonneg_right ?_ hL0
  gcongr
