import SlabHeat3D.M4RiseMeet
import SlabHeat3D.M4RiseSplit
import SlabHeat3D.M4WeakSlab

/-!
# M4: the rise term of the single step of le:gr-weak (input `h4`)

growing.tex, proof of le:gr-weak: "the rise with (ii) or (iv) according as
`I` meets its three new legs or not". Each insertion `E_J` of `rise_split`
is bounded, after the time integral with a weight of modulus at most one, by
`riseC‖z‖‖g‖`: by (iv) (`slab_gr_read_four`) if `J` misses `I`, and by (ii)
(`slab_meet_insert`) integrated against `ϱ` otherwise. Averaging over the
permutations gives the input `h4` of `weak_step` for `Q=-ε𝖱x_{i-2}`:
`∫_0^h|w⟨g,D_IV^{(I)}(t)Q⟩|≤ε(d+1)riseC‖x_{i-2}‖‖g‖` (`rise_h4`).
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
local notation "⟪" x ", " y "⟫" => @inner ℝ _ _ x y

/-- `√(P⁵)K`, so that `meetC=(meetR·ϱ)²`. -/
def meetR (ν C : ℝ) : ℝ := Real.sqrt (physRowConst ν^5)*EulerSum.mixedCost44 ν C

theorem meetC_eq (ν C t : ℝ) : meetC ν C t=(meetR ν C*markDecay t)^2 := by
  rw [meetC,meetR,mul_pow,mul_pow,mul_pow,Real.sq_sqrt (pow_nonneg (physRowConst_nonneg ν) _)]; ring

theorem restK_mono {N N' : ℕ} (hN : N ≤ N') {h : ℝ} (hh : 0 ≤ h) : restK ν ε N h ≤ restK ν ε N' h := by
  have hr : grRate ν ε N ≤ grRate ν ε N' := by
    unfold grRate
    have : (N:ℝ) ≤ N' := by exact_mod_cast hN
    have hl : 0 ≤ legC ν ε := Real.sqrt_nonneg _
    gcongr
  unfold restK
  exact Real.sqrt_le_sqrt (by gcongr)

theorem readC2_mono {C h : ℝ} (hc : 0<C) (hh : 0 ≤ h) {n₀ n₁ n₂ N : ℕ} (h0 : n₀ ≤ N) (h1 : n₁ ≤ N)
    (h2 : n₂ ≤ N) : readC2 ν ε C h n₀ n₁ n₂ ≤ readC2 ν ε C h N N N := by
  have hQ : 0 ≤ pairQ ν C := mul_nonneg (EulerSum.mixed_cost_pos (ν:=ν) hc).le (Real.sqrt_nonneg _)
  have hR1 : 0 ≤ readC1 ν C := by
    unfold readC1; have := physRowConst_nonneg ν; have := (EulerSum.mixed_cost_pos (ν:=ν) hc).le; positivity
  have k1 := restK_mono (ν:=ν) (ε:=ε) h1 hh
  have k2 := restK_mono (ν:=ν) (ε:=ε) h2 hh
  have p1 : 0 ≤ restK ν ε n₁ h := Real.sqrt_nonneg _
  have p2 : 0 ≤ restK ν ε n₂ h := Real.sqrt_nonneg _
  have p3 : 0 ≤ restK ν ε N h := Real.sqrt_nonneg _
  have c0 : (n₀:ℝ) ≤ N := by exact_mod_cast h0
  unfold readC2
  gcongr

/-- The uniform constant of one insertion, `N` the number of marked pairs. -/
def riseC (ν ε C h : ℝ) (N : ℕ) : ℝ :=
  (readC1 ν C+readC2 ν ε C h N N N)/2+13*(restK ν ε N h*meetR ν C)

/-- **One insertion meeting the reading, integrated in time.** -/
theorem insert_meet_int {j : ℕ} (sl : Fin 3 → Fin j) (hsl : Injective sl) (sJ : Fin 3 → Fin j)
    (hsJ : Injective sJ) (d : J) {C h : ℝ} (hc : 0<C) (hh : 0 ≤ h)
    (decay : ∀ u ∈ Set.Icc (0:ℝ) h,positionMaximum U U⁻¹ u≤C*(1+u)^(-((7:ℝ)/6)))
    (p : Fin 3 → Bool) (τ : Fin 3 → I → Option I) (hτ : ∀ k,OptInj (τ k))
    (hmeet : ∃ k,sJ k ∈ Set.range sl) (hεR : 6*(ε/ν^4)*(offPairs sl).card ≤ 1)
    (w : ℝ → ℝ) (hw : Continuous w) (hw1 : ∀ t ∈ Set.Icc 0 h,|w t| ≤ 1)
    (f : PiLp 2 (fun _ : I => Ten J j)) (g : EuclideanSpace ℝ (I × (Rest sl → J))) :
    ∫ t in (0)..h,|w t*⟪g, readL sl hsl (fun k i => offCol U (p k) (τ k) i)
        (NormedSpace.exp (t • bI sl aP A ε) (insJ sJ d (fun _ l => energyPositionRow U⁻¹ l) f.ofLp))⟫| ≤
      13*(restK ν ε (offPairs sl).card h*meetR ν C)*‖f‖*‖g‖ := by
  set R := readL sl hsl (fun k i => offCol U (p k) (τ k) i)
  set B := bI sl aP A ε
  set X := insJ sJ d (fun _ l => energyPositionRow U⁻¹ l) f.ofLp
  set Kv := restK ν ε (offPairs sl).card h
  have hKv : 0 ≤ Kv := Real.sqrt_nonneg _
  have hmR : 0 ≤ meetR ν C := mul_nonneg (Real.sqrt_nonneg _) (EulerSum.mixed_cost_pos (ν:=ν) hc).le
  have hf : ∑ l,‖f.ofLp l‖^2=‖f‖^2 := by rw [PiLp.norm_sq_eq_of_L2]
  have pt : ∀ t ∈ Set.Icc 0 h,|w t*⟪g, R (NormedSpace.exp (t • B) X)⟫| ≤
      Kv*meetR ν C*‖f‖*‖g‖*(1+|t|)^(-((14:ℝ)/13)) := by
    intro t ht
    have dec : ∀ u ∈ Set.Icc (0:ℝ) t,positionMaximum U U⁻¹ u≤C*(1+u)^(-((7:ℝ)/6)) :=
      fun u hu => decay u ⟨hu.1,hu.2.trans ht.2⟩
    have hR2 : ‖R (NormedSpace.exp (t • B) X)‖^2 ≤ (Kv*(meetR ν C*markDecay t)*‖f‖)^2 := by
      rw [norm_readL_sq]
      refine (read3_vI sl aP A ε hsl d _ t X).trans ?_
      have hm := slab_meet_insert hν hε hs sl hsl sJ hsJ d hc ht.1 dec p τ hτ f.ofLp hmeet
      rw [meetC_eq,hf] at hm
      have hr : ‖NormedSpace.exp (t • bRest sl aP A ε)‖ ≤ Kv :=
        (slab_rest_norm hν hε hs sl hεR ht.1).trans (sqrt_rate_mono (ν:=ν) (ε:=ε) _ ht.2)
      have hr2 : ‖NormedSpace.exp (t • bRest sl aP A ε)‖^2 ≤ Kv^2 := pow_le_pow_left₀ (norm_nonneg _) hr 2
      calc _ ≤ Kv^2*∑ q,read3 sl hsl (fun k i => offCol U (p k) (τ k) i)
            (u3 sl (flowMat (energyDriftMatrix U)ᵀ t) X) q^2 :=
            mul_le_mul_of_nonneg_right hr2 (sum_nonneg fun _ _ => sq_nonneg _)
        _ ≤ Kv^2*((meetR ν C*markDecay t)^2*‖f‖^2) := mul_le_mul_of_nonneg_left hm (sq_nonneg _)
        _ = _ := by ring
    have hRn : ‖R (NormedSpace.exp (t • B) X)‖ ≤ Kv*(meetR ν C*markDecay t)*‖f‖ :=
      abs_le_of_sq_le_sq' hR2 (by have := (mark_decay_pos ht.1).le; positivity) |>.2
    have hmd : markDecay t=(1+|t|)^(-((14:ℝ)/13)) := by rw [markDecay,abs_of_nonneg ht.1]
    rw [abs_mul]
    calc abs (w t)*abs ⟪g, R (NormedSpace.exp (t • B) X)⟫ ≤ 1*(‖g‖*‖R (NormedSpace.exp (t • B) X)‖) :=
          mul_le_mul (hw1 t ht) (abs_real_inner_le_norm _ _) (abs_nonneg _) zero_le_one
      _ ≤ 1*(‖g‖*(Kv*(meetR ν C*markDecay t)*‖f‖)) := by gcongr
      _ = _ := by rw [hmd]; ring
  have c1 : Continuous fun t => |w t*⟪g, R (NormedSpace.exp (t • B) X)⟫| :=
    (hw.mul (continuous_const.inner (R.continuous.comp ((exp_cont B).clm_apply continuous_const)))).abs
  have c2 : Continuous fun t : ℝ => Kv*meetR ν C*‖f‖*‖g‖*(1+|t|)^(-((14:ℝ)/13)) :=
    continuous_const.mul ((continuous_const.add continuous_abs).rpow_const fun x => Or.inl (by
      simp only [Pi.add_apply]; positivity))
  calc ∫ t in (0)..h,|w t*⟪g, R (NormedSpace.exp (t • B) X)⟫|
      ≤ ∫ t in (0)..h,Kv*meetR ν C*‖f‖*‖g‖*(1+|t|)^(-((14:ℝ)/13)) :=
        intervalIntegral.integral_mono_on hh (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _) pt
    _ = Kv*meetR ν C*‖f‖*‖g‖*∫ t in (0)..h,(1+|t|)^(-((14:ℝ)/13)) := intervalIntegral.integral_const_mul _ _
    _ ≤ Kv*meetR ν C*‖f‖*‖g‖*13 := by gcongr; exact markDecay_integral_le hh
    _ = _ := by ring

/-- **One insertion, either case**: `≤riseC‖z‖‖g‖`. -/
theorem insert_int {j : ℕ} (sl : Fin 3 → Fin j) (hsl : Injective sl) (sJ : Fin 3 → Fin j)
    (hsJ : Injective sJ) (d : J) {C h : ℝ} (hc : 0<C) (hh : 0 ≤ h)
    (decay : ∀ u ∈ Set.Icc (0:ℝ) h,positionMaximum U U⁻¹ u≤C*(1+u)^(-((7:ℝ)/6)))
    (p : Fin 3 → Bool) (τ : Fin 3 → I → Option I) (hτ : ∀ k,OptInj (τ k))
    (hεN : 6*(ε/ν^4)*(pairs j).card ≤ 1)
    (w : ℝ → ℝ) (hw : Continuous w) (hw1 : ∀ t ∈ Set.Icc 0 h,|w t| ≤ 1)
    (f : PiLp 2 (fun _ : I => Ten J j)) (g : EuclideanSpace ℝ (I × (Rest sl → J))) :
    ∫ t in (0)..h,|w t*⟪g, readL sl hsl (fun k i => offCol U (p k) (τ k) i)
        (NormedSpace.exp (t • bI sl aP A ε) (insJ sJ d (fun _ l => energyPositionRow U⁻¹ l) f.ofLp))⟫| ≤
      riseC ν ε C h (pairs j).card*‖f‖*‖g‖ := by
  have hεR : 6*(ε/ν^4)*(offPairs sl).card ≤ 1 := by
    refine le_trans ?_ hεN
    have : ((offPairs sl).card : ℝ) ≤ (pairs j).card := by exact_mod_cast card_le_card (offPairs_sub sl)
    have : 0 ≤ ε/ν^4 := by positivity
    nlinarith
  have hfg : 0 ≤ ‖f‖*‖g‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hQ : 0 ≤ pairQ ν C := mul_nonneg (EulerSum.mixed_cost_pos (ν:=ν) hc).le (Real.sqrt_nonneg _)
  have hR1 : 0 ≤ readC1 ν C := by
    unfold readC1; have := physRowConst_nonneg ν; have := (EulerSum.mixed_cost_pos (ν:=ν) hc).le; positivity
  have hR2 : ∀ a b c : ℕ,0 ≤ readC2 ν ε C h a b c := fun a b c => by unfold readC2; positivity
  have hmR : 0 ≤ meetR ν C := mul_nonneg (Real.sqrt_nonneg _) (EulerSum.mixed_cost_pos (ν:=ν) hc).le
  have hoff : (offPairs sl).card ≤ (pairs j).card := card_le_card (offPairs_sub sl)
  by_cases hm : ∃ k,sJ k ∈ Set.range sl
  · refine (insert_meet_int hν hε hs sl hsl sJ hsJ d hc hh decay p τ hτ hm hεR w hw hw1 f g).trans ?_
    have k := restK_mono (ν:=ν) (ε:=ε) hoff hh
    have : 13*(restK ν ε (offPairs sl).card h*meetR ν C) ≤ riseC ν ε C h (pairs j).card := by
      unfold riseC
      have : 0 ≤ (readC1 ν C+readC2 ν ε C h (pairs j).card (pairs j).card (pairs j).card)/2 := by
        have := hR2 (pairs j).card (pairs j).card (pairs j).card; positivity
      have : restK ν ε (offPairs sl).card h*meetR ν C ≤ restK ν ε (pairs j).card h*meetR ν C :=
        mul_le_mul_of_nonneg_right k hmR
      linarith
    calc _ = 13*(restK ν ε (offPairs sl).card h*meetR ν C)*(‖f‖*‖g‖) := by ring
      _ ≤ riseC ν ε C h (pairs j).card*(‖f‖*‖g‖) := mul_le_mul_of_nonneg_right this hfg
      _ = _ := by ring
  · push_neg at hm
    have h4 := slab_gr_read_four hν hε hs sl hsl sJ hsJ hm d hc hh decay p τ hτ (fun _ => false) hεR w hw hw1 f g
    simp only [← pos_row] at h4
    refine h4.trans ?_
    have m2 := readC2_mono (ν:=ν) (ε:=ε) hc hh (N:=(pairs j).card)
      (n₀:=((offPairs sl) \ offS (offPairs sl) sJ).card) (n₁:=(offS (offPairs sl) sJ).card)
      (n₂:=(offPairs sl).card)
      ((card_le_card (sdiff_subset (s:=offPairs sl))).trans hoff)
      ((card_le_card (offS_sub (offPairs sl) sJ)).trans hoff) hoff
    have : (readC1 ν C+readC2 ν ε C h ((offPairs sl) \ offS (offPairs sl) sJ).card (offS (offPairs sl) sJ).card
        (offPairs sl).card)/2 ≤ riseC ν ε C h (pairs j).card := by
      unfold riseC
      have : 0 ≤ 13*(restK ν ε (pairs j).card h*meetR ν C) := by
        have : 0 ≤ restK ν ε (pairs j).card h := Real.sqrt_nonneg _; positivity
      linarith
    calc _ = (readC1 ν C+readC2 ν ε C h ((offPairs sl) \ offS (offPairs sl) sJ).card
          (offS (offPairs sl) sJ).card (offPairs sl).card)/2*(‖f‖*‖g‖) := by ring
      _ ≤ riseC ν ε C h (pairs j).card*(‖f‖*‖g‖) := mul_le_mul_of_nonneg_right this hfg
      _ = _ := by ring

theorem riseC_nonneg {C h : ℝ} (hc : 0<C) (hh : 0 ≤ h) (N : ℕ) : 0 ≤ riseC ν ε C h N := by
  have hR1 : 0 ≤ readC1 ν C := by
    unfold readC1; have := physRowConst_nonneg ν; have := (EulerSum.mixed_cost_pos (ν:=ν) hc).le; positivity
  have hR2 : 0 ≤ readC2 ν ε C h N N N := by unfold readC2; positivity
  have hmR : 0 ≤ meetR ν C := mul_nonneg (Real.sqrt_nonneg _) (EulerSum.mixed_cost_pos (ν:=ν) hc).le
  have : 0 ≤ restK ν ε N h := Real.sqrt_nonneg _
  unfold riseC; positivity

/-- **The rise term, input `h4` of `weak_step`**: for a symmetric `a` of degree `d+1`,
`∫_0^h|w⟨g,D_IV^{(I)}(t)(c𝖱a)⟩|≤|c|(d+1)riseC‖a‖‖g‖`. -/
theorem rise_h4 {d : ℕ} (sl : Fin 3 → Fin (d+3)) (hsl : Injective sl) {a : SlotArray J (d+1)}
    (ha : SlotSymmetric a) (dd : J) {C h : ℝ} (hc : 0<C) (hh : 0 ≤ h)
    (decay : ∀ u ∈ Set.Icc (0:ℝ) h,positionMaximum U U⁻¹ u≤C*(1+u)^(-((7:ℝ)/6)))
    (p : Fin 3 → Bool) (τ : Fin 3 → I → Option I) (hτ : ∀ k,OptInj (τ k))
    (hεN : 6*(ε/ν^4)*(pairs (d+3)).card ≤ 1)
    (w : ℝ → ℝ) (hw : Continuous w) (hw1 : ∀ t ∈ Set.Icc 0 h,|w t| ≤ 1) (c : ℝ)
    (g : EuclideanSpace ℝ (I × (Rest sl → J))) :
    ∫ t in (0)..h,|w t*⟪g, readL sl hsl (fun k i => offCol U (p k) (τ k) i)
        (NormedSpace.exp (t • bI sl aP A ε) (c • (WithLp.toLp 2 (slotRaise U⁻¹ a) : Ten J (d+3))))⟫| ≤
      abs c*((d:ℝ)+1)*riseC ν ε C h (pairs (d+3)).card*‖(WithLp.toLp 2 a : Ten J (d+1))‖*‖g‖ := by
  set R := readL sl hsl (fun k i => offCol U (p k) (τ k) i)
  set B := bI sl aP A ε
  set X : Equiv.Perm (Fin (d+3)) → Ten J (d+3) :=
    fun σ => insJ (riseSlots σ) dd (fun _ l => energyPositionRow U⁻¹ l) (riseTen a σ dd)
  set k : ℝ := -((d:ℝ)+1)/((d+3).factorial:ℝ)
  set ρ := riseC ν ε C h (pairs (d+3)).card
  have hρ : 0 ≤ ρ := riseC_nonneg hc hh _
  have hsplit : (WithLp.toLp 2 (slotRaise U⁻¹ a) : Ten J (d+3))=k • ∑ σ,X σ := rise_split U⁻¹ ha dd
  have e : ∀ t,w t*⟪g, R (NormedSpace.exp (t • B) (c • (WithLp.toLp 2 (slotRaise U⁻¹ a) : Ten J (d+3))))⟫=
      ∑ σ,(c*k)*(w t*⟪g, R (NormedSpace.exp (t • B) (X σ))⟫) := by
    intro t
    rw [hsplit,smul_smul,map_smul,map_smul,inner_smul_right,map_sum,map_sum,inner_sum,Finset.mul_sum,
      Finset.mul_sum]
    exact sum_congr rfl fun σ _ => by ring
  have cf : ∀ Y,Continuous fun t => w t*⟪g, R (NormedSpace.exp (t • B) Y)⟫ := fun Y =>
    hw.mul (continuous_const.inner (R.continuous.comp ((exp_cont B).clm_apply continuous_const)))
  have hf : ∀ σ,‖(WithLp.toLp 2 (riseTen a σ dd) : PiLp 2 (fun _ : I => Ten J (d+3)))‖ ≤
      ‖(WithLp.toLp 2 a : Ten J (d+1))‖ := by
    intro σ
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
    rw [PiLp.norm_sq_eq_of_L2]
    exact riseTen_norm a σ dd
  have hk : abs (c*k)*((d+3).factorial:ℝ)=abs c*((d:ℝ)+1) := by
    have hF : (0:ℝ)<(d+3).factorial := by exact_mod_cast Nat.factorial_pos _
    rw [abs_mul,abs_div,abs_neg,abs_of_pos hF,abs_of_pos (by positivity : (0:ℝ)<(d:ℝ)+1)]
    field_simp
  calc ∫ t in (0)..h,|w t*⟪g, R (NormedSpace.exp (t • B) (c • (WithLp.toLp 2 (slotRaise U⁻¹ a) : Ten J (d+3))))⟫|
      = ∫ t in (0)..h,|∑ σ,(c*k)*(w t*⟪g, R (NormedSpace.exp (t • B) (X σ))⟫)| := by simp only [e]
    _ ≤ ∫ t in (0)..h,∑ σ,abs (c*k)*|w t*⟪g, R (NormedSpace.exp (t • B) (X σ))⟫| := by
        refine intervalIntegral.integral_mono_on hh ?_ ?_ fun t _ => ?_
        · exact (continuous_finset_sum _ fun σ _ => continuous_const.mul (cf (X σ))).abs.intervalIntegrable _ _
        · exact (continuous_finset_sum _ fun σ _ => continuous_const.mul (cf (X σ)).abs).intervalIntegrable _ _
        · refine (abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
          exact sum_congr rfl fun σ _ => abs_mul _ _
    _ = ∑ σ,abs (c*k)*∫ t in (0)..h,|w t*⟪g, R (NormedSpace.exp (t • B) (X σ))⟫| := by
        refine (intervalIntegral.integral_finset_sum fun σ _ =>
          (continuous_const.mul (cf (X σ)).abs).intervalIntegrable _ _).trans ?_
        exact sum_congr rfl fun σ _ => intervalIntegral.integral_const_mul _ _
    _ ≤ ∑ σ : Equiv.Perm (Fin (d+3)),abs (c*k)*(ρ*‖(WithLp.toLp 2 a : Ten J (d+1))‖*‖g‖) := by
        refine sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        refine (insert_int hν hε hs sl hsl (riseSlots σ) (fun k k' e => by_contra fun h => riseSlots_ne σ h e) dd hc hh decay p τ hτ hεN w hw hw1
          (WithLp.toLp 2 (riseTen a σ dd)) g).trans ?_
        gcongr
        exact hf σ
    _ = _ := by
        rw [sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul,← mul_assoc,mul_comm _ (abs (c*k)),hk]
        ring

end

end SlabHeat3D
