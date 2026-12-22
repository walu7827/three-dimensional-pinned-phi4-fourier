import SlabHeat3D.M4ReadThreeSlab
import SlabHeat3D.M4ReadFourSlab

/-!
# M4: the concrete inputs of the single step of le:gr-weak

growing.tex, proof of le:gr-weak: "The first term costs `Ch^{-1/2}` by
Lemma le:gr-read(i), …, the same-degree pairs are integrated with (ii)".

* `slab_read_vI` — `∫_0^h‖D_IV^{(I)}(t)f‖²≤K_v²·(i)‖f‖²`, the input `h1` of
  `weak_step`;
* `slab_meet_le`, `slab_meet_int` — the same-degree pairs meeting `I`:
  `‖D_IV^{(I)}(s)(𝖡_j-𝖡^{(I)})K‖≤K_rϱ(s)‖K‖` and its integral `≤13K_r‖K‖`, the
  input `h2`.
-/

namespace SlabHeat3D
open Matrix Finset Function FiniteMin Tensor
open scoped BigOperators Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

variable {ν ε : ℝ} (hν : 0<ν) (hε : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one hε hs
local notation "A" => (energyDriftMatrix U)ᵀ
local notation "aP" => fun i => energyPositionRow U⁻¹ i

/-- **le:gr-read (i) for `V^{(I)}`** (the input `h1` of `weak_step`). -/
theorem slab_read_vI {j : ℕ} (sl : Fin 3 → Fin j) (hsl : Injective sl) (d : J) {C h : ℝ} (hc : 0<C)
    (hh : 0 ≤ h) (decay : ∀ u ∈ Set.Icc (0:ℝ) h,positionMaximum U U⁻¹ u≤C*(1+u)^(-((7:ℝ)/6)))
    (p : Fin 3 → Bool) (τ : Fin 3 → I → Option I) (hτ : ∀ k,OptInj (τ k))
    (hεR : 6*(ε/ν^4)*(offPairs sl).card ≤ 1) (f : Ten J j) :
    ∫ t in (0)..h,‖readL sl hsl (fun k i => offCol U (p k) (τ k) i)
        (NormedSpace.exp (t • bI sl aP A ε) f)‖^2 ≤
      restK ν ε (offPairs sl).card h^2*
        (2*(physRowConst ν*physRowConst ν)*(13*EulerSum.mixedCost44 ν C)*‖f‖^2) := by
  set cols : Fin 3 → I → J → ℝ := fun k i => offCol U (p k) (τ k) i
  set R := readL sl hsl cols
  set B0 := bI sl aP A ε
  set Kv := restK ν ε (offPairs sl).card h
  have pt : ∀ t ∈ Set.Icc 0 h,‖R (NormedSpace.exp (t • B0) f)‖^2 ≤ Kv^2*∑ q,read3 sl hsl cols
      (legOp (flowMat A t) (sl 0) (legOp (flowMat A t) (sl 1) (legOp (flowMat A t) (sl 2) f))) q^2 := by
    intro t ht
    rw [norm_readL_sq]
    refine (read3_vI sl aP A ε hsl d cols t f).trans (mul_le_mul_of_nonneg_right ?_
      (sum_nonneg fun _ _ => sq_nonneg _))
    exact pow_le_pow_left₀ (norm_nonneg _) ((slab_rest_norm hν hε hs sl hεR ht.1).trans
      (sqrt_rate_mono _ ht.2)) 2
  have c1 : Continuous fun t : ℝ => ‖R (NormedSpace.exp (t • B0) f)‖^2 :=
    (R.continuous.comp ((ContinuousLinearMap.apply ℝ _ f).continuous.comp (exp_cont B0))).norm.pow 2
  have e2 : ∀ t : ℝ,∑ q,read3 sl hsl cols
      (legOp (flowMat A t) (sl 0) (legOp (flowMat A t) (sl 1) (legOp (flowMat A t) (sl 2) f))) q^2=
      ‖R (NormedSpace.exp (t • legOp A (sl 0)) (NormedSpace.exp (t • legOp A (sl 1))
        (NormedSpace.exp (t • legOp A (sl 2)) f)))‖^2 := by
    intro t; rw [exp_legOp,exp_legOp,exp_legOp,norm_readL_sq]
  have c2 : Continuous fun t : ℝ => ∑ q,read3 sl hsl cols
      (legOp (flowMat A t) (sl 0) (legOp (flowMat A t) (sl 1) (legOp (flowMat A t) (sl 2) f))) q^2 := by
    simp_rw [e2]
    exact (R.continuous.comp ((exp_cont _).clm_apply ((exp_cont _).clm_apply
      ((exp_cont _).clm_apply continuous_const)))).norm.pow 2
  calc ∫ t in (0)..h,‖R (NormedSpace.exp (t • B0) f)‖^2
      ≤ ∫ t in (0)..h,Kv^2*∑ q,read3 sl hsl cols
        (legOp (flowMat A t) (sl 0) (legOp (flowMat A t) (sl 1) (legOp (flowMat A t) (sl 2) f))) q^2 :=
        intervalIntegral.integral_mono_on hh (c1.intervalIntegrable _ _)
          ((continuous_const.mul c2).intervalIntegrable _ _) pt
    _ = Kv^2*∫ t in (0)..h,∑ q,read3 sl hsl cols
        (legOp (flowMat A t) (sl 0) (legOp (flowMat A t) (sl 1) (legOp (flowMat A t) (sl 2) f))) q^2 :=
        intervalIntegral.integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (slab_gr_read_ten hν hε hs sl hsl hc hh decay p τ hτ f)
        (sq_nonneg _)

/-- **The same-degree pairs meeting `I`**, read along `V^{(I)}`
(le:gr-read (ii) via `read_diff`). -/
theorem slab_meet_le {j : ℕ} (sl : Fin 3 → Fin j) (hsl : Injective sl) (d : J) {C h : ℝ} (hc : 0<C)
    (decay : ∀ u ∈ Set.Icc (0:ℝ) h,positionMaximum U U⁻¹ u≤C*(1+u)^(-((7:ℝ)/6)))
    (p : Fin 3 → Bool) (τ : Fin 3 → I → Option I) (hτ : ∀ k,OptInj (τ k))
    (hεN : 6*(ε/ν^4)*(pairs j).card ≤ 1) (K : Ten J j) {s : ℝ} (hsI : s ∈ Set.Icc 0 h) :
    ‖readL sl hsl (fun k i => offCol U (p k) (τ k) i)
        (NormedSpace.exp (s • bI sl aP A ε) ((bOp (j:=j) aP A ε-bI sl aP A ε) K))‖ ≤
      restK ν ε (offPairs sl).card h*(|ε*3| *(pairs j \ offPairs sl).card*(pairQ ν C*(2*legC ν ε)))*
        (1+|s|)^(-((14:ℝ)/13))*‖K‖ := by
  set cols : Fin 3 → I → J → ℝ := fun k i => offCol U (p k) (τ k) i
  set R := readL sl hsl cols
  set B := bOp (j:=j) aP A ε
  set B0 := bI sl aP A ε
  set Kv := restK ν ε (offPairs sl).card h
  set Kr := Kv*(|ε*3| *(pairs j \ offPairs sl).card*(pairQ ν C*(2*legC ν ε)))
  set ρ : ℝ → ℝ := fun s => Kr*(1+|s|)^(-((14:ℝ)/13))
  have hP := physRowConst_nonneg ν
  have hεR : 6*(ε/ν^4)*(offPairs sl).card ≤ 1 := by
    refine le_trans ?_ hεN
    have : ((offPairs sl).card : ℝ) ≤ (pairs j).card := by exact_mod_cast card_le_card (offPairs_sub sl)
    have : 0 ≤ ε/ν^4 := by positivity
    nlinarith
  change ‖R (NormedSpace.exp (s • B0) ((B-B0) K))‖ ≤ ρ s*‖K‖
  have dec : ∀ u ∈ Set.Icc (0:ℝ) s,positionMaximum U U⁻¹ u≤C*(1+u)^(-((7:ℝ)/6)) :=
    fun u hu => decay u ⟨hu.1,hu.2.trans hsI.2⟩
  have hD := read_diff sl aP A ε hsl d cols s (κ:=EulerSum.mixedCost44 ν C*markDecay s)
    (β:=physRowConst ν) (L:=physRowConst ν) (βa:=physRowConst ν) (La:=physRowConst ν) (c₀:=legC ν ε)
    (fun k i l => ?_) (fun k v => ?_) (one_le_physRowConst ν) (fun k i => ?_) hP (fun v => ?_) hP hP
    (fun i => ?_) (slab_leg_bound hν hε hs) K
  rotate_left
  · rw [flowMat_transpose_mulVec]; beta_reduce; rw [← position_site_row]
    exact slab_entry_le hν hε hs hc hsI.1 dec _ _ _ l i
  · simp_rw [flowMat_transpose_mulVec]; exact slab_prop_bessel hν hε hs _ _ (hτ k) hsI.1 v
  · rw [flowMat_transpose_mulVec]; exact slab_prop_length hν hε hs _ _ hsI.1 i
  · simp_rw [← position_site_row]; exact site_row_bessel hν hε hs false v
  · beta_reduce; rw [← position_site_row]; exact site_row_length hν hε hs false i
  refine hD.trans ?_
  have hm : 0 ≤ EulerSum.mixedCost44 ν C*markDecay s :=
    mul_nonneg (EulerSum.mixed_cost_pos hc).le (mark_decay_pos hsI.1).le
  have esq : Real.sqrt (physRowConst ν*(EulerSum.mixedCost44 ν C*markDecay s)^2*
      (physRowConst ν*physRowConst ν^2)*(physRowConst ν*physRowConst ν))=
      EulerSum.mixedCost44 ν C*markDecay s*Real.sqrt (physRowConst ν*(physRowConst ν*physRowConst ν^2)*
        (physRowConst ν*physRowConst ν)) := by
    rw [show physRowConst ν*(EulerSum.mixedCost44 ν C*markDecay s)^2*(physRowConst ν*physRowConst ν^2)*
        (physRowConst ν*physRowConst ν)=(EulerSum.mixedCost44 ν C*markDecay s)^2*
          (physRowConst ν*(physRowConst ν*physRowConst ν^2)*(physRowConst ν*physRowConst ν)) by ring,
      Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hm]
  rw [esq]
  have hrest : ‖NormedSpace.exp (s • bRest sl aP A ε)‖ ≤ Kv :=
    (slab_rest_norm hν hε hs sl hεR hsI.1).trans (sqrt_rate_mono _ hsI.2)
  have hc0 : 0 ≤ legC ν ε := Real.sqrt_nonneg _
  have hmd : markDecay s=(1+|s|)^(-((14:ℝ)/13)) := by rw [markDecay,abs_of_nonneg hsI.1]
  calc ‖NormedSpace.exp (s • bRest sl aP A ε)‖*(|ε*3| *(pairs j \ offPairs sl).card*
        (EulerSum.mixedCost44 ν C*markDecay s*Real.sqrt (physRowConst ν*(physRowConst ν*physRowConst ν^2)*
          (physRowConst ν*physRowConst ν))*(2*legC ν ε)))*‖K‖
      ≤ Kv*(|ε*3| *(pairs j \ offPairs sl).card*
        (EulerSum.mixedCost44 ν C*markDecay s*Real.sqrt (physRowConst ν*(physRowConst ν*physRowConst ν^2)*
          (physRowConst ν*physRowConst ν))*(2*legC ν ε)))*‖K‖ := by gcongr
    _ = ρ s*‖K‖ := by simp only [ρ,Kr,pairQ,← hmd]; ring

/-- The integrated form: `∫_0^h‖D_IV^{(I)}(s)(𝖡_j-𝖡^{(I)})K‖≤13K_r‖K‖`. -/
theorem slab_meet_int {j : ℕ} (sl : Fin 3 → Fin j) (hsl : Injective sl) (d : J) {C h : ℝ} (hc : 0<C)
    (hh : 0 ≤ h) (decay : ∀ u ∈ Set.Icc (0:ℝ) h,positionMaximum U U⁻¹ u≤C*(1+u)^(-((7:ℝ)/6)))
    (p : Fin 3 → Bool) (τ : Fin 3 → I → Option I) (hτ : ∀ k,OptInj (τ k))
    (hεN : 6*(ε/ν^4)*(pairs j).card ≤ 1) (K : Ten J j) :
    ∫ s in (0)..h,‖readL sl hsl (fun k i => offCol U (p k) (τ k) i)
        (NormedSpace.exp (s • bI sl aP A ε) ((bOp (j:=j) aP A ε-bI sl aP A ε) K))‖ ≤
      13*(restK ν ε (offPairs sl).card h*(|ε*3| *(pairs j \ offPairs sl).card*(pairQ ν C*(2*legC ν ε))))*‖K‖ := by
  set Kr := restK ν ε (offPairs sl).card h*(|ε*3| *(pairs j \ offPairs sl).card*(pairQ ν C*(2*legC ν ε)))
  set R := readL sl hsl (fun k i => offCol U (p k) (τ k) i)
  set B0 := bI sl aP A ε
  set B := bOp (j:=j) aP A ε
  have hQ : 0 ≤ pairQ ν C := mul_nonneg (EulerSum.mixed_cost_pos hc).le (Real.sqrt_nonneg _)
  have hKr : 0 ≤ Kr := mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _))
    (mul_nonneg hQ (by have : 0 ≤ legC ν ε := Real.sqrt_nonneg _; linarith)))
  have c1 : Continuous fun s : ℝ => ‖R (NormedSpace.exp (s • B0) ((B-B0) K))‖ :=
    (R.continuous.comp ((ContinuousLinearMap.apply ℝ _ ((B-B0) K)).continuous.comp (exp_cont B0))).norm
  have cρ : Continuous fun s : ℝ => Kr*(1+|s|)^(-((14:ℝ)/13))*‖K‖ :=
    (continuous_const.mul ((continuous_const.add continuous_abs).rpow_const fun x => Or.inl (by
      simp only [Pi.add_apply]; positivity))).mul continuous_const
  calc ∫ s in (0)..h,‖R (NormedSpace.exp (s • B0) ((B-B0) K))‖
      ≤ ∫ s in (0)..h,Kr*(1+|s|)^(-((14:ℝ)/13))*‖K‖ :=
        intervalIntegral.integral_mono_on hh (c1.intervalIntegrable _ _) (cρ.intervalIntegrable _ _)
          fun s hsI => slab_meet_le hν hε hs sl hsl d hc decay p τ hτ hεN K hsI
    _ = Kr*(∫ s in (0)..h,(1+|s|)^(-((14:ℝ)/13)))*‖K‖ := by
        rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_const_mul]
    _ ≤ Kr*13*‖K‖ := by gcongr; exact markDecay_integral_le hh
    _ = _ := by ring

end

end SlabHeat3D
