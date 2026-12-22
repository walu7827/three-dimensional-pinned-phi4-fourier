import SlabHeat3D.M4ReadThree
import SlabHeat3D.M4ReadTwoSlab
import SlabHeat3D.M4GrVSub
import SlabHeat3D.M4GrVSlab
import SlabHeat3D.M4Duhamel

/-!
# M4: le:gr-read (iii) on the slab

growing.tex, proof of le:gr-read (iii): "Write Duhamel's formula relative to
`V^{(I)}`. The difference of generators contains only pairs meeting `I`, at
most `C(j+1)` terms with a factor `ε`; by (ii) and Lemma le:gr-V its reading
is at most `Cε(j+1)‖ϱ‖_{L¹}‖f‖` at every time. Square, integrate up to `h`
and use `ε²h(j+1)^6≤c`."

* `slab_rest_norm`, `slab_full_norm` — Lemma le:gr-V for `𝖡_rest` and `𝖡_j`;
* `slab_gr_read_three` — `∫_0^h‖D_IV_j(t)f‖²dt` is at most
  `2K_v²·(i)‖f‖²+2h(K_b‖f‖·13K_r)²`, with `K_r=K_v·3|ε|N_I·Q·2c₀` and `N_I` the
  number of pairs meeting `I` (`≤3j`). The last term is the paper's
  `C ε²h(j+1)²‖f‖²`; the smallness `ε²h(j+1)^6≤c` is applied where the lemma
  is used.
-/

namespace SlabHeat3D
open Matrix Finset Function FiniteMin Tensor
open scoped BigOperators Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Tensor
variable {J : Type*} [Fintype J] [DecidableEq J] {j : ℕ} {I : Type*} [Fintype I]

theorem bOpLS_scale (s ε : ℝ) (a : I → J → ℝ) (L : Finset (Fin j)) (S : Finset (Fin j × Fin j))
    (A : Matrix J J ℝ) : bOpLS (fun i c => s*a i c) L S A ε=bOpLS a L S A (s^4*ε) := by
  simp only [bOpLS,pOpS,pairD_scale,smul_smul]
  congr 1
  simp only [ContinuousLinearMap.smul_comp,← smul_sum,smul_smul]; ring_nf

theorem opNorm_of_sq {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
    [NormedSpace ℝ W] (T : V →L[ℝ] W) {C : ℝ} (hC : 0 ≤ C) (h : ∀ K,‖T K‖^2 ≤ C*‖K‖^2) :
    ‖T‖ ≤ Real.sqrt C :=
  T.opNorm_le_bound (Real.sqrt_nonneg _) fun K => by
    rw [← Real.sqrt_sq (norm_nonneg (T K)),← Real.sqrt_sq (norm_nonneg K),← Real.sqrt_mul hC]
    exact Real.sqrt_le_sqrt (h K)

end Tensor

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

variable {ν ε : ℝ} (hν : 0<ν) (hε : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one hε hs
local notation "A" => (energyDriftMatrix U)ᵀ
local notation "aP" => fun i => energyPositionRow U⁻¹ i

/-- `c₀=√(2K+8)`, the bound of one transposed drift leg. -/
def legC (ν ε : ℝ) : ℝ := Real.sqrt (2*stiffK ν 1 ε+8)

/-- The exponential rate of le:gr-V with `N` pairs. -/
def grRate (ν ε : ℝ) (N : ℕ) : ℝ := 2*(36*(ε/ν^4)^2*N^2*legC ν ε)

theorem grRate_nonneg (N : ℕ) : 0 ≤ grRate ν ε N := by
  unfold grRate legC; positivity

theorem slab_leg_bound {j : ℕ} (r : Fin j) (y : Ten J j) : ‖legOp A r y‖ ≤ legC ν ε*‖y‖ := by
  have hK : 0 ≤ 2*stiffK ν 1 ε+8 := by unfold stiffK; positivity
  refine Tensor.norm_legOp_le _ r (Real.sqrt_nonneg _) (fun v => ?_) y
  rw [Real.sq_sqrt hK]
  have := driftT_sq_le hν zero_le_one hε hs v
  simpa [mulVec,dotProduct] using this

/-- **le:gr-V for `𝖡_rest`** (the generator of `V_{j-3}`). -/
theorem slab_rest_norm {j : ℕ} (sl : Fin 3 → Fin j) (hεN : 6*(ε/ν^4)*(offPairs sl).card ≤ 1) {t : ℝ}
    (ht : 0 ≤ t) :
    ‖NormedSpace.exp (t • bRest sl aP A ε)‖ ≤ Real.sqrt (2*Real.exp (grRate ν ε (offPairs sl).card*t)) := by
  refine opNorm_of_sq _ (by positivity) fun K => ?_
  have ea : (fun i => energyPositionRow U⁻¹ i)=fun i c => ν⁻¹*slabReading hν zero_le_one hε hs i c := by
    funext i c; simp only [slabReading,← mul_assoc,inv_mul_cancel₀ hν.ne',one_mul]
  have es : ν⁻¹^4*ε=ε/ν^4 := by rw [inv_pow,inv_mul_eq_div]
  simp only [bRest]
  rw [ea,Tensor.bOpLS_scale,es]
  refine Tensor.gr_V_LS _ _ (offPairs_sub sl) (offPairs_rest sl) (Sum.inl (0,(0,0)))
    (slabReading_bessel hν zero_le_one hε hs) (Sum.elim (fun _ : I => (0:ℝ)) friction) (fun c => ?_)
    (driftT_symm_part hν zero_le_one hε hs) (Real.sqrt_nonneg _) (slab_leg_bound hν hε hs)
    (by positivity) hεN K ht
  cases c
  · exact le_rfl
  · exact slabFriction_nonneg _

/-- **le:gr-V for `𝖡_j`.** -/
theorem slab_full_norm {j : ℕ} (hεN : 6*(ε/ν^4)*(pairs j).card ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    ‖NormedSpace.exp (t • bOp (j:=j) aP A ε)‖ ≤ Real.sqrt (2*Real.exp (grRate ν ε (pairs j).card*t)) :=
  opNorm_of_sq _ (by positivity) fun K => slab_gr_V hν zero_le_one hε hs hεN K ht

theorem sqrt_rate_mono (N : ℕ) {t h : ℝ} (ht : t ≤ h) :
    Real.sqrt (2*Real.exp (grRate ν ε N*t)) ≤ Real.sqrt (2*Real.exp (grRate ν ε N*h)) :=
  Real.sqrt_le_sqrt (by gcongr; exact grRate_nonneg N)

/-- `K_v`, the bound of `e^{t𝖡_rest}` on `[0,h]`. -/
def restK (ν ε : ℝ) (N : ℕ) (h : ℝ) : ℝ := Real.sqrt (2*Real.exp (grRate ν ε N*h))

/-- `Q`, the slab constant of (ii) for one pair at decay `ϱ=1`. -/
def pairQ (ν C : ℝ) : ℝ := EulerSum.mixedCost44 ν C*
  Real.sqrt (physRowConst ν*(physRowConst ν*physRowConst ν^2)*(physRowConst ν*physRowConst ν))

/-- **le:gr-read (iii) on the slab**:
`∫_0^h‖D_IV_j(t)f‖²dt≤2K_v²·(i)‖f‖²+2h(K_b‖f‖·13K_r)²`. -/
theorem slab_gr_read_three {j : ℕ} (sl : Fin 3 → Fin j) (hsl : Injective sl) (d : J) {C h : ℝ} (hc : 0<C)
    (hh : 0 ≤ h) (decay : ∀ u ∈ Set.Icc (0:ℝ) h,positionMaximum U U⁻¹ u≤C*(1+u)^(-((7:ℝ)/6)))
    (p : Fin 3 → Bool) (τ : Fin 3 → I → Option I) (hτ : ∀ k,OptInj (τ k))
    (hεN : 6*(ε/ν^4)*(pairs j).card ≤ 1) (f : Ten J j) :
    ∫ t in (0)..h,‖readL sl hsl (fun k i => offCol U (p k) (τ k) i)
        (NormedSpace.exp (t • bOp (j:=j) aP A ε) f)‖^2 ≤
      2*(restK ν ε (offPairs sl).card h^2*
          (2*(physRowConst ν*physRowConst ν)*(13*EulerSum.mixedCost44 ν C)*‖f‖^2))+
        2*h*(restK ν ε (pairs j).card h*‖f‖*
          (13*(restK ν ε (offPairs sl).card h*(|ε*3| *(pairs j \ offPairs sl).card*
            (pairQ ν C*(2*legC ν ε))))))^2 := by
  set cols : Fin 3 → I → J → ℝ := fun k i => offCol U (p k) (τ k) i
  set R := readL sl hsl cols
  set B := bOp (j:=j) aP A ε
  set B0 := bI sl aP A ε
  set Kv := restK ν ε (offPairs sl).card h
  set Kb := restK ν ε (pairs j).card h
  set Kr := Kv*(|ε*3| *(pairs j \ offPairs sl).card*(pairQ ν C*(2*legC ν ε)))
  have hP := physRowConst_nonneg ν
  have hQ : 0 ≤ pairQ ν C := mul_nonneg (EulerSum.mixed_cost_pos hc).le (Real.sqrt_nonneg _)
  have hKv : 0 ≤ Kv := Real.sqrt_nonneg _
  have hKr : 0 ≤ Kr := by
    have : 0 ≤ legC ν ε := Real.sqrt_nonneg _
    exact mul_nonneg hKv (mul_nonneg (mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _))
      (mul_nonneg hQ (by linarith)))
  have hεR : 6*(ε/ν^4)*(offPairs sl).card ≤ 1 := by
    refine le_trans ?_ hεN
    have : ((offPairs sl).card : ℝ) ≤ (pairs j).card := by exact_mod_cast card_le_card (offPairs_sub sl)
    have : 0 ≤ ε/ν^4 := by positivity
    nlinarith
  set ρ : ℝ → ℝ := fun s => Kr*(1+|s|)^(-((14:ℝ)/13))
  have hρc : Continuous ρ := continuous_const.mul
    ((continuous_const.add continuous_abs).rpow_const fun x => Or.inl (by simp only [Pi.add_apply]; positivity))
  have hρ0 : ∀ s ∈ Set.Icc 0 h,0 ≤ ρ s := fun s _ => mul_nonneg hKr (Real.rpow_nonneg (by positivity) _)
  have hρ : ∀ s ∈ Set.Icc 0 h,‖R.comp (NormedSpace.exp (s • B0) * (B-B0))‖ ≤ ρ s := by
    intro s hsI
    refine R.comp _ |>.opNorm_le_bound (hρ0 s hsI) fun K => ?_
    change ‖R (NormedSpace.exp (s • B0) ((B-B0) K))‖ ≤ _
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
  have hK : ∀ s ∈ Set.Icc 0 h,‖NormedSpace.exp (s • B)‖ ≤ Kb := fun s hsI =>
    (slab_full_norm hν hε hs hεN hsI.1).trans (sqrt_rate_mono _ hsI.2)
  have D := duhamel_read_sq B B0 R hh ρ hρc hρ0 hρ hK f
  refine D.trans (add_le_add (mul_le_mul_of_nonneg_left ?_ two_pos.le) ?_)
  · -- the reading of `V^{(I)}`: `(i)` times `K_v²`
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
  · -- the Duhamel term: `∫_0^hϱ≤13`
    have hI : ∫ s in (0)..h,ρ s ≤ 13*Kr := by
      simp only [ρ]
      rw [intervalIntegral.integral_const_mul,mul_comm]
      exact mul_le_mul_of_nonneg_right (markDecay_integral_le hh) hKr
    have hI0 : 0 ≤ ∫ s in (0)..h,ρ s := intervalIntegral.integral_nonneg hh fun s hsI => hρ0 s hsI
    have hKb : 0 ≤ Kb*‖f‖ := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hKb hI0)
      (mul_le_mul_of_nonneg_left hI hKb) 2) (by positivity)

end

end SlabHeat3D
