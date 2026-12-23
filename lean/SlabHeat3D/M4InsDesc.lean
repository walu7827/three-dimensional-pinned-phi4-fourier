import SlabHeat3D.M4OldPart
import SlabHeat3D.M4Alloc
import SlabHeat3D.M4TwoInsSlab

/-!
# M4: the descent of a rise followed by insertions (le:gr-identities, second line)

growing.tex, proof of le:gr-identities: "Below `U_*`, a term with `l'≥1` insertions in the current
interval gains `U_*/n`". By the allocation formula (`recZ_alloc`) a term with `m≥1` insertions after
the last rise carries the weight `(ε²t)^m/m!≤ε²t·e^{b_0r}` at the time `t` since that rise. The
descent of such a term is read through a pair of its three read legs (`read3_le_two`); the
insertions move onto the reading columns (`grP_read`, iterated: `pairB_pow`). If a read leg is
new, the integrable maximal entry pays (`two_new_slab`) and the weight `ε²t` gives
`ε²∫_0^Nt\,ϱ(t)dt≤Cε²N^{12/13}`; if all three read legs are old, the time-square average of the
previous level pays (`two_old_slab`), as for the rise without insertions.

This file: the descent of a symmetric tensor is bounded by its return column (`desc_sym_le`),
the rise is the average of its rise terms (`rise_sum`), and two-leg reading bounds pass through
the powers of `𝒫` (`PairB`, `pairB_grP`, `pairB_pow`).
-/

namespace SlabHeat3D
open Matrix Finset Function FiniteMin Tensor
open scoped BigOperators Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false

theorem commute_exp_smul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] {P X : V →L[ℝ] V}
    (h : Commute P X) (t : ℝ) : Commute P (NormedSpace.exp (t • X)) :=
  (h.smul_right t).exp_right

section general
variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "J" => SlabCoord I

/-- **The descent of a symmetric tensor is bounded by its return column.** -/
theorem desc_sym_le (A : Matrix I I ℝ) (d : ℕ) (Y : Ten J (d+3)) (hY : ∀ p,permL p Y=Y) :
    ‖descL A d Y‖ ≤ (((d+3).factorial:ℝ)/((d+1).factorial:ℝ))*((d:ℝ)+1)*‖retL A d Y‖ := by
  have hS : SlotSymmetric Y.ofLp := fun p t => congrFun (congrArg WithLp.ofLp (hY p)) t
  have e : ContinuousLinearMap.adjoint (riseL A d) Y=(-((d:ℝ)+1)) • symL (d+1) (retL A d Y) := by
    ext t
    rw [adj_rise_apply,slot_sym_fixed hS]
    rfl
  have hc : 0 ≤ ((d+3).factorial:ℝ)/((d+1).factorial:ℝ) := by positivity
  simp only [descL,ContinuousLinearMap.smul_apply,e,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_nonneg hc]
  rw [abs_of_nonneg (by positivity : (0:ℝ) ≤ (d:ℝ)+1),mul_assoc]
  gcongr
  exact norm_symL_le _ _

/-- **The rise as the average of its rise terms**: for symmetric `x`,
`𝖱x=-(d+1)/(d+3)!·∑_σE_σx`. -/
theorem rise_sum (A : Matrix I I ℝ) (d : ℕ) (dd : J) (x : Ten J (d+1)) (hx : SlotSymmetric x.ofLp) :
    riseL A d x=(-(((d:ℝ)+1)/((d+3).factorial:ℝ))) • ∑ σ : Equiv.Perm (Fin (d+3)),
      insJ (riseSlots σ) dd (fun _ l => energyPositionRow A l) (fun l => riseTenL σ dd l x) := by
  ext t
  show slotRaise A x.ofLp t=_
  simp only [slotRaise,slot_sym_fixed hx,slotSym,WithLp.ofLp_smul,WithLp.ofLp_sum,Pi.smul_apply,
    Finset.sum_apply,smul_eq_mul]
  have e : ∀ c : Equiv.Perm (Fin (d+3)),(insJ (riseSlots c) dd (fun _ l => energyPositionRow A l)
      (fun l => riseTenL c dd l x)).ofLp t=slotInsert A x.ofLp (slotPerm c t) := fun c => insJ_rise A x.ofLp c dd t
  simp only [e]
  ring

end general

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
variable {ν ε : ℝ} (hν : 0<ν) (hε : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one hε hs
local notation "D" => energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs)

/-- **Two-leg readings at one pair**: for reading times `h₀≤h_k≤T`, momentum/position choices and
injective site maps, `‖D_s(h,τ)W‖≤B`. -/
def PairB {j : ℕ} (s2 : Fin 2 → Fin j) (hs2 : Injective s2) (W : Ten J j) (T h0 B : ℝ) : Prop :=
  ∀ (h : Fin 2 → ℝ) (p : Fin 2 → Bool) (τm : Fin 2 → I → Option I),(∀ k,h0 ≤ h k) → (∀ k,h k ≤ T) →
    (∀ k,OptInj (τm k)) → ‖readML s2 hs2 (rdCol hν hε hs h p τm) W‖ ≤ B

/-- **One insertion keeps the pair readings** (`grP_read`), the window shrinking by `H+τ_max`. -/
theorem pairB_grP {j : ℕ} (s2 : Fin 2 → Fin j) (hs2 : Injective s2) (dd : J) {ι : Type*} [Fintype ι]
    {H τmax T h0 B : ℝ} (hH : 0 ≤ H) (hτmax : 0 ≤ τmax) (a τ : ι → ℝ) (hτ : ∀ ν',0 ≤ H+τ ν') (hτ' : ∀ ν',τ ν' ≤ τmax)
    (z : ι → ℤ × ℤ) {W : Ten J j} (hW : PairB hν hε hs s2 hs2 W (T+(H+τmax)) h0 B) :
    PairB hν hε hs s2 hs2 (grP U H a τ z j W) T h0 ((j:ℝ)*(∑ ν',|a ν'|)*B) := by
  intro h p τm hlo hhi hτm
  refine (grP_read hν hε hs s2 hs2 hH a τ hτ z h p τm dd W).trans ?_
  calc ∑ i : Fin j,∑ ν',abs (a ν')*‖readML s2 hs2 (rdCol hν hε hs (insH s2 H (τ ν') i h) p
        (insT (n:=n) (M:=M) s2 (z ν') i τm)) W‖
      ≤ ∑ i : Fin j,∑ ν',abs (a ν')*B := by
        refine sum_le_sum fun i _ => sum_le_sum fun ν' _ => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        refine hW _ p _ (fun k => ?_) (fun k => ?_) (insT_inj s2 (z ν') i hτm)
        · unfold insH; split_ifs
          · linarith [hlo k,hτ ν']
          · linarith [hlo k]
        · unfold insH; split_ifs
          · linarith [hhi k,hτ' ν']
          · linarith [hhi k,hτ' ν',hτ ν']
    _ = (j:ℝ)*(∑ ν',|a ν'|)*B := by
        rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← sum_mul,mul_assoc]

/-- **`m` insertions keep the pair readings**, at the cost `(j∑|a|)^m`. -/
theorem pairB_pow {j : ℕ} (s2 : Fin 2 → Fin j) (hs2 : Injective s2) (dd : J) {ι : Type*} [Fintype ι]
    {H τmax h0 : ℝ} (hH : 0 ≤ H) (hτmax : 0 ≤ τmax) (a τ : ι → ℝ) (hτ : ∀ ν',0 ≤ H+τ ν') (hτ' : ∀ ν',τ ν' ≤ τmax)
    (z : ι → ℤ × ℤ) (m : ℕ) {T B : ℝ} {W : Ten J j} (hW : PairB hν hε hs s2 hs2 W (T+m*(H+τmax)) h0 B) :
    PairB hν hε hs s2 hs2 (((grP U H a τ z j)^m) W) T h0 (((j:ℝ)*(∑ ν',|a ν'|))^m*B) := by
  induction m generalizing T with
  | zero => simpa using hW
  | succ m ih =>
      have h1 := ih (T:=T+(H+τmax)) (by
        have : T+(H+τmax)+(m:ℝ)*(H+τmax)=T+((m+1:ℕ):ℝ)*(H+τmax) := by push_cast; ring
        rw [this]; exact hW)
      have h2 := pairB_grP hν hε hs s2 hs2 dd hH hτmax a τ hτ hτ' z h1
      rw [pow_succ',ContinuousLinearMap.mul_apply]
      convert h2 using 1
      ring

/-- `∫_0^Nt\,ϱ(t)dt≤(13/12)(1+N)^{12/13}`. -/
theorem int_t_mark {N : ℝ} (hN : 0 ≤ N) :
    ∫ t in (0)..N,t*markDecay t ≤ 13/12*(1+N)^((12:ℝ)/13) := by
  have hle : ∀ t ∈ Set.Icc (0:ℝ) N,t*markDecay t ≤ (1+t)^(-((1:ℝ)/13)) := fun t ht => by
    have h1 : (0:ℝ)<1+t := by linarith [ht.1]
    have e : (1+t)^(-((1:ℝ)/13))=(1+t)*markDecay t := by
      unfold markDecay
      rw [show -((1:ℝ)/13)=1+(-((14:ℝ)/13)) by norm_num,Real.rpow_add h1,Real.rpow_one]
    rw [e]
    exact mul_le_mul_of_nonneg_right (by linarith) (mark_decay_pos ht.1).le
  have hc1 : ContinuousOn (fun t => t*markDecay t) (Set.uIcc 0 N) :=
    continuousOn_id.mul (mark_cont_on le_rfl hN)
  have hc2 : ContinuousOn (fun t : ℝ => (1+t)^(-((1:ℝ)/13))) (Set.uIcc 0 N) := by
    rw [Set.uIcc_of_le hN]
    exact ContinuousOn.rpow_const (continuousOn_const.add continuousOn_id) fun t ht => Or.inl (by linarith [ht.1])
  refine (intervalIntegral.integral_mono_on hN hc1.intervalIntegrable hc2.intervalIntegrable hle).trans ?_
  have e := intervalIntegral.integral_comp_add_left (fun t : ℝ => t^(-((1:ℝ)/13))) (a:=0) (b:=N) 1
  simp only at e
  rw [e,integral_rpow (Or.inl (by norm_num)),add_zero,Real.one_rpow]
  have : (0:ℝ) ≤ (1+N)^((12:ℝ)/13) := by positivity
  norm_num
  linarith

/-- **Readings meeting a new leg, after the weight `|w(t)|≤κt`**: the pair readings of the
time-averaged rise term are at most `κ√(P³)KX(13/12)(1+N)^{12/13}`. -/
theorem pairB_new (hn : 0<n) {d : ℕ} (s2 : Fin 2 → Fin (d+3)) (hs2 : Injective s2) (σ : Equiv.Perm (Fin (d+3)))
    (dd : J) {C N T' κ1 X : ℝ} (hc : 0<C) (hN : 0 ≤ N) (hκ : 0 ≤ κ1)
    (decay : ∀ u ∈ Set.Icc (0:ℝ) (N+T'),positionMaximum U U⁻¹ u≤C*(1+u)^(-((7:ℝ)/6)))
    (hmeet : ∃ k,s2 k ∈ Set.range (riseSlots σ)) (x : ℝ → Ten J (d+1)) (hx : Continuous x)
    (wt : ℝ → ℝ) (hwt : Continuous wt) (hw : ∀ t ∈ Set.Icc 0 N,|wt t| ≤ κ1*t)
    (hX : ∀ t ∈ Set.Icc 0 N,‖x t‖ ≤ X) :
    PairB hν hε hs s2 hs2 (∫ t in (0)..N,wt t • NormedSpace.exp (t • cSum (j:=d+3) (D)ᵀ)
        (insJ (riseSlots σ) dd (fun _ l => energyPositionRow U⁻¹ l) (fun l => riseTenL σ dd l (x t)))) T' 0
      (κ1*(√(physRowConst ν^3)*EulerSum.mixedCost44 ν C*X)*(13/12*(1+N)^((12:ℝ)/13))) := by
  intro h p τm hlo hhi hτm
  have hP := physRowConst_nonneg ν
  have hK := (EulerSum.mixed_cost_pos (ν:=ν) hc).le
  have hX0 : 0 ≤ X := (norm_nonneg _).trans (hX 0 ⟨le_rfl,hN⟩)
  set R := readML s2 hs2 (rdCol hν hε hs h p τm)
  have hcont : Continuous fun t => wt t • NormedSpace.exp (t • cSum (j:=d+3) (D)ᵀ)
      (insJ (riseSlots σ) dd (fun _ l => energyPositionRow U⁻¹ l) (fun l => riseTenL σ dd l (x t))) :=
    hwt.smul (rise_term_cont hν hε hs σ dd x hx)
  set g : ℝ → ℝ := fun t => κ1*(√(physRowConst ν^3)*EulerSum.mixedCost44 ν C*X)*(t*markDecay t)
  have hg : IntervalIntegrable g MeasureTheory.volume 0 N :=
    ((continuousOn_const.mul (continuousOn_id.mul (mark_cont_on le_rfl hN))).intervalIntegrable)
  rw [← R.intervalIntegral_comp_comm (hcont.intervalIntegrable 0 N)]
  refine (intervalIntegral.norm_integral_le_of_norm_le hN (MeasureTheory.ae_of_all _ fun t ht => ?_) hg).trans ?_
  · have ht' : t ∈ Set.Icc 0 N := ⟨ht.1.le,ht.2⟩
    rw [map_smul,norm_smul,Real.norm_eq_abs]
    have h2 := two_new_slab hν hε hs hn s2 hs2 σ dd hc ht'.1 h (le_refl (0:ℝ)) hlo
      (fun k u hu => decay u ⟨hu.1,hu.2.trans (by linarith [hhi k,ht'.2])⟩) p τm hτm hmeet (x t).ofLp
    rw [← norm_readML_sq] at h2
    have hsq : ‖R (NormedSpace.exp (t • cSum (j:=d+3) (D)ᵀ)
        (insJ (riseSlots σ) dd (fun _ l => energyPositionRow U⁻¹ l) (fun l => riseTenL σ dd l (x t))))‖^2 ≤
        (√(physRowConst ν^3)*(EulerSum.mixedCost44 ν C*markDecay (t+0))*‖x t‖)^2 := by
      rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
      exact h2
    have hm0 := (mark_decay_pos (show 0 ≤ t+0 by linarith [ht'.1])).le
    have h3 := (pow_le_pow_iff_left₀ (norm_nonneg _)
      (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg hK hm0)) (norm_nonneg _)) (by norm_num)).mp hsq
    rw [add_zero] at h3
    have hm := (mark_decay_pos ht'.1).le
    calc abs (wt t)*‖R (NormedSpace.exp (t • cSum (j:=d+3) (D)ᵀ)
          (insJ (riseSlots σ) dd (fun _ l => energyPositionRow U⁻¹ l) (fun l => riseTenL σ dd l (x t))))‖
        ≤ (κ1*t)*(√(physRowConst ν^3)*(EulerSum.mixedCost44 ν C*markDecay t)*X) := by
          refine mul_le_mul (hw t ht') (h3.trans ?_) (norm_nonneg _) (by nlinarith [ht'.1])
          exact mul_le_mul_of_nonneg_left (hX t ht') (by positivity)
      _ = g t := by simp only [g]; ring
  · simp only [g]
    rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left (int_t_mark hN) (by positivity)

/-- **Readings of two old legs**: the pair readings of the time-averaged rise term at two old
slots are at most `√(2P²·13K·A²·5(1+B)n^{9/10})` (time-square average of the previous level,
`two_old_slab`, `TwoRd`, `brk_sq_int`). -/
theorem pairB_old (hn : 0<n) {d : ℕ} (σ : Equiv.Perm (Fin (d+3))) (s2' : Fin 2 → Fin d) (hs2' : Injective s2')
    (dd : J) {C N B T' T A : ℝ} (hc : 0<C) (hN : 0 ≤ N) (hNB : N ≤ n*B)
    (decay : ∀ u ∈ Set.Icc (0:ℝ) N,positionMaximum U U⁻¹ u≤C*(1+u)^(-((7:ℝ)/6)))
    (x : ℝ → Ten J (d+1)) (hx : Continuous x) (wt : ℝ → ℝ) (hwt : Continuous wt)
    (hw1 : ∀ t ∈ Set.Icc 0 N,|wt t| ≤ 1) (hA : 0 ≤ A) (hT : N+T' ≤ T)
    (hTw : ∀ t ∈ Set.Icc 0 N,TwoRd hν hε hs (x t) T A) :
    PairB hν hε hs (oldSlots σ s2') (oldSlots_inj σ s2' hs2') (∫ t in (0)..N,wt t •
        NormedSpace.exp (t • cSum (j:=d+3) (D)ᵀ)
        (insJ (riseSlots σ) dd (fun _ l => energyPositionRow U⁻¹ l) (fun l => riseTenL σ dd l (x t)))) T' 0
      (√(2*(physRowConst ν*physRowConst ν)*(13*EulerSum.mixedCost44 ν C)*
        (A^2*(5*(1+B)*(n:ℝ)^((9:ℝ)/10))))) := by
  intro h p τm hlo hhi hτm
  have h2 := two_old_slab hν hε hs hn σ s2' hs2' dd hc hN decay h p τm x hx wt hwt hw1
  have hK : 0 ≤ 2*(physRowConst ν*physRowConst ν)*(13*EulerSum.mixedCost44 ν C) := by
    have := (EulerSum.mixed_cost_pos (ν:=ν) hc).le
    have := physRowConst_nonneg ν
    positivity
  have hint : ∫ t in (0)..N,‖readML (prevSlots s2') (prevSlots_inj s2' hs2')
      (rdCol hν hε hs (fun k => t+h k) p τm) (x t)‖^2 ≤ A^2*(5*(1+B)*(n:ℝ)^((9:ℝ)/10)) := by
    have hc2 : ContinuousOn (fun t => (A*brk n (t+0))^2) (Set.uIcc 0 N) := by
      rw [Set.uIcc_of_le hN]
      exact ((brk_cont n le_rfl).mono Set.Icc_subset_Ici_self).const_smul (A^2) |>.congr fun t _ => by
        simp only [smul_eq_mul]; ring
    refine (intervalIntegral.integral_mono_on hN
      ((readML_rd_cont hν hε hs (prevSlots s2') (prevSlots_inj s2' hs2') h p τm x hx).intervalIntegrable _ _)
      hc2.intervalIntegrable fun t ht => ?_).trans ?_
    · have := hTw t ht (prevSlots s2') (prevSlots_inj s2' hs2') t (fun k => t+h k) ht.1
        (fun k => by linarith [hlo k]) (fun k => by linarith [hhi k,ht.2]) p τm hτm
      rw [add_zero]
      exact pow_le_pow_left₀ (norm_nonneg _) this 2
    · simp_rw [mul_pow]
      rw [intervalIntegral.integral_const_mul]
      gcongr
      exact brk_sq_int hn hN hNB le_rfl
  have h3 : ‖readML (oldSlots σ s2') (oldSlots_inj σ s2' hs2') (rdCol hν hε hs h p τm) (∫ t in (0)..N,wt t •
        NormedSpace.exp (t • cSum (j:=d+3) (D)ᵀ)
        (insJ (riseSlots σ) dd (fun _ l => energyPositionRow U⁻¹ l) (fun l => riseTenL σ dd l (x t))))‖^2 ≤
      2*(physRowConst ν*physRowConst ν)*(13*EulerSum.mixedCost44 ν C)*(A^2*(5*(1+B)*(n:ℝ)^((9:ℝ)/10))) :=
    h2.trans (mul_le_mul_of_nonneg_left hint hK)
  calc _ = √(‖readML (oldSlots σ s2') (oldSlots_inj σ s2' hs2') (rdCol hν hε hs h p τm) (∫ t in (0)..N,wt t •
        NormedSpace.exp (t • cSum (j:=d+3) (D)ᵀ)
        (insJ (riseSlots σ) dd (fun _ l => energyPositionRow U⁻¹ l) (fun l => riseTenL σ dd l (x t))))‖^2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ _ := Real.sqrt_le_sqrt h3

/-- **The return column of one rise term after `m` insertions**: read through a pair of the
three read legs, a new one if there is one (`pairB_new`), otherwise two old ones (`pairB_old`). -/
theorem ret_pow_sigma (hn : 0<n) {d : ℕ} (σ : Equiv.Perm (Fin (d+3))) (dd : J) {ι : Type*} [Fintype ι]
    {H τmax : ℝ} (hH : 0 ≤ H) (hτmax : 0 ≤ τmax) (a τ : ι → ℝ) (hτ : ∀ ν',0 ≤ H+τ ν') (hτ' : ∀ ν',τ ν' ≤ τmax)
    (z : ι → ℤ × ℤ) (m : ℕ) {C N B T A κ1 X : ℝ} (hc : 0<C) (hN : 0 ≤ N) (hκ : 0 ≤ κ1) (hNB : N ≤ n*B)
    (decay : ∀ u ∈ Set.Icc (0:ℝ) (N+(0+m*(H+τmax))),positionMaximum U U⁻¹ u≤C*(1+u)^(-((7:ℝ)/6)))
    (x : ℝ → Ten J (d+1)) (hx : Continuous x) (wt : ℝ → ℝ) (hwt : Continuous wt)
    (hw1 : ∀ t ∈ Set.Icc 0 N,|wt t| ≤ 1) (hw : ∀ t ∈ Set.Icc 0 N,|wt t| ≤ κ1*t)
    (hX : ∀ t ∈ Set.Icc 0 N,‖x t‖ ≤ X) (hA : 0 ≤ A) (hT : N+(0+m*(H+τmax)) ≤ T)
    (hTw : ∀ t ∈ Set.Icc 0 N,TwoRd hν hε hs (x t) T A) :
    ‖retL U⁻¹ d (((grP U H a τ z (d+3))^m) (∫ t in (0)..N,wt t • NormedSpace.exp (t • cSum (j:=d+3) (D)ᵀ)
        (insJ (riseSlots σ) dd (fun _ l => energyPositionRow U⁻¹ l) (fun l => riseTenL σ dd l (x t)))))‖ ≤
      √(physRowConst ν)*((((d+3:ℕ):ℝ)*(∑ ν',|a ν'|))^m*
        (κ1*(√(physRowConst ν^3)*EulerSum.mixedCost44 ν C*X)*(13/12*(1+N)^((12:ℝ)/13))+
          √(2*(physRowConst ν*physRowConst ν)*(13*EulerSum.mixedCost44 ν C)*(A^2*(5*(1+B)*(n:ℝ)^((9:ℝ)/10)))))) := by
  set Y := ∫ t in (0)..N,wt t • NormedSpace.exp (t • cSum (j:=d+3) (D)ᵀ)
        (insJ (riseSlots σ) dd (fun _ l => energyPositionRow U⁻¹ l) (fun l => riseTenL σ dd l (x t)))
  set W := ((grP U H a τ z (d+3))^m) Y
  set S := ((d+3:ℕ):ℝ)*(∑ ν',|a ν'|)
  set Bn := κ1*(√(physRowConst ν^3)*EulerSum.mixedCost44 ν C*X)*(13/12*(1+N)^((12:ℝ)/13))
  set Bo := √(2*(physRowConst ν*physRowConst ν)*(13*EulerSum.mixedCost44 ν C)*(A^2*(5*(1+B)*(n:ℝ)^((9:ℝ)/10))))
  have hP := physRowConst_nonneg ν
  have hK := (EulerSum.mixed_cost_pos (ν:=ν) hc).le
  have hX0 : 0 ≤ X := (norm_nonneg _).trans (hX 0 ⟨le_rfl,hN⟩)
  have hS : 0 ≤ S := by positivity
  have hBn : 0 ≤ Bn := by positivity
  have hBo : 0 ≤ Bo := Real.sqrt_nonneg _
  have ec : ∀ e : Fin 2 → Fin 3,(fun k : Fin 2 => (fun (_ : Fin 3) (i : I) => energyPositionRow U⁻¹ i) (e k))=
      rdCol hν hε hs (fun _ => 0) (fun _ => false) (fun _ => some) := fun e => by
    funext k i; exact (rdCol_zero_pos hν hε hs k i).symm
  have hsome : ∀ k : Fin 2,OptInj ((fun _ => (some : I → Option I)) k) := fun _ i i' y h1 h2 =>
    Option.some.inj (h1.trans h2.symm)
  -- the bound from a pair reading
  have fin : ∀ (e : Fin 2 → Fin 3) (he : Injective e) (k0 : Fin 3) (hk0 : ∀ k,e k ≠ k0) {Bp : ℝ},
      0 ≤ Bp → ‖readML (firstThree d ∘ e) ((firstThree_inj d).comp he)
        (rdCol hν hε hs (fun _ => 0) (fun _ => false) (fun _ => some)) W‖ ≤ Bp →
      ‖retL U⁻¹ d W‖ ≤ √(physRowConst ν)*Bp := fun e he k0 hk0 Bp hBp hr => by
    rw [norm_retL,return_read_sq,show (WithLp.toLp 2 W.ofLp : Ten J (d+3))=W from rfl]
    have h3 := read3_le_two (firstThree d) (firstThree_inj d) (fun _ i => energyPositionRow U⁻¹ i) k0 e he hk0
      hP (fun i => posRow_length hν hε hs i) dd W
    rw [ec e] at h3
    calc √(∑ q,read3 (firstThree d) (firstThree_inj d) (fun _ i => energyPositionRow U⁻¹ i) W q^2)
        ≤ √(physRowConst ν*Bp^2) := Real.sqrt_le_sqrt (h3.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) hr 2) hP))
      _ = √(physRowConst ν)*Bp := by rw [Real.sqrt_mul hP,Real.sqrt_sq hBp]
  by_cases hnew : ∃ q : Fin 3,firstThree d q ∈ Set.range (riseSlots σ)
  · obtain ⟨qn,hqn⟩ := hnew
    obtain ⟨b,c,h1,h2,h3⟩ := fin3_other qn
    have he : Injective ![qn,b] := vec2_inj h1
    have hk0 : ∀ k,![qn,b] k ≠ c := fun k => by fin_cases k <;> simp [h2,h3]
    have hpB := pairB_new hν hε hs hn (firstThree d ∘ ![qn,b]) ((firstThree_inj d).comp he) σ dd hc hN hκ decay
      ⟨0,by simpa using hqn⟩ x hx wt hwt hw hX
    have hpow := pairB_pow hν hε hs _ _ dd hH hτmax a τ hτ hτ' z m (T:=0) hpB
    refine (fin _ he c hk0 (by positivity) (hpow _ _ _ (fun _ => le_rfl) (fun _ => le_rfl) hsome)).trans ?_
    gcongr
    exact le_add_of_nonneg_right hBo
  · push Not at hnew
    obtain ⟨m0,hm0⟩ := old_slot σ (hnew 0)
    obtain ⟨m1,hm1⟩ := old_slot σ (hnew 1)
    have hs2' : Injective ![m0,m1] := vec2_inj fun e01 =>
      absurd (firstThree_inj d (hm0.symm.trans (e01 ▸ hm1))) (by decide)
    have he : Injective ![(0:Fin 3),1] := vec2_inj (by decide)
    have hk0 : ∀ k,![(0:Fin 3),1] k ≠ 2 := fun k => by fin_cases k <;> decide
    have es : firstThree d ∘ ![(0:Fin 3),1]=oldSlots σ ![m0,m1] := by
      funext k; fin_cases k
      · exact hm0.symm
      · exact hm1.symm
    have hm0' : (0:ℝ) ≤ 0+m*(H+τmax) := by positivity
    have hpB := pairB_old hν hε hs hn σ ![m0,m1] hs2' dd hc hN hNB
      (fun u hu => decay u ⟨hu.1,hu.2.trans (by linarith)⟩) x hx wt hwt hw1 hA hT hTw
    have hpow := pairB_pow hν hε hs _ _ dd hH hτmax a τ hτ hτ' z m (T:=0) hpB
    have hr := hpow (fun _ => 0) (fun _ => false) (fun _ => some) (fun _ => le_rfl) (fun _ => le_rfl) hsome
    rw [← norm_readML_congr es ((firstThree_inj d).comp he)] at hr
    refine (fin _ he 2 hk0 (by positivity) hr).trans ?_
    gcongr
    exact le_add_of_nonneg_left hBn

/-- **The descent of a rise followed by `m` insertions** (le:gr-identities, second line, "a term
with `l'≥1` insertions"): for symmetric `x` and weights `|w|≤1`, `|w(t)|≤κt`,
`‖∫_0^Nw\,𝖣^↓e^{t𝖢}𝒫^m𝖱x(t)dt‖≤c_d√P(j∑|a|)^m(B_{\rm new}+B_{\rm old})`. -/
theorem ins_desc_slab (hn : 0<n) {d : ℕ} (dd : J) {ι : Type*} [Fintype ι]
    {H τmax : ℝ} (hH : 0 ≤ H) (hτmax : 0 ≤ τmax) (a τ : ι → ℝ) (hτ : ∀ ν',0 ≤ H+τ ν') (hτ' : ∀ ν',τ ν' ≤ τmax)
    (z : ι → ℤ × ℤ) (m : ℕ) {C N B T A κ1 X : ℝ} (hc : 0<C) (hN : 0 ≤ N) (hκ : 0 ≤ κ1) (hNB : N ≤ n*B)
    (decay : ∀ u ∈ Set.Icc (0:ℝ) (N+(0+m*(H+τmax))),positionMaximum U U⁻¹ u≤C*(1+u)^(-((7:ℝ)/6)))
    (x : ℝ → Ten J (d+1)) (hx : Continuous x) (hsym : ∀ t,SlotSymmetric (x t).ofLp)
    (wt : ℝ → ℝ) (hwt : Continuous wt)
    (hw1 : ∀ t ∈ Set.Icc 0 N,|wt t| ≤ 1) (hw : ∀ t ∈ Set.Icc 0 N,|wt t| ≤ κ1*t)
    (hX : ∀ t ∈ Set.Icc 0 N,‖x t‖ ≤ X) (hA : 0 ≤ A) (hT : N+(0+m*(H+τmax)) ≤ T)
    (hTw : ∀ t ∈ Set.Icc 0 N,TwoRd hν hε hs (x t) T A) :
    ‖∫ t in (0)..N,wt t • descL U⁻¹ d (NormedSpace.exp (t • cSum (j:=d+3) (D)ᵀ)
        (((grP U H a τ z (d+3))^m) (riseL U⁻¹ d (x t))))‖ ≤
      ((((d+3).factorial:ℝ)/((d+1).factorial:ℝ))*((d:ℝ)+1)^2)*
      (√(physRowConst ν)*((((d+3:ℕ):ℝ)*(∑ ν',|a ν'|))^m*
        (κ1*(√(physRowConst ν^3)*EulerSum.mixedCost44 ν C*X)*(13/12*(1+N)^((12:ℝ)/13))+
          √(2*(physRowConst ν*physRowConst ν)*(13*EulerSum.mixedCost44 ν C)*(A^2*(5*(1+B)*(n:ℝ)^((9:ℝ)/10))))))) := by
  set P := grP U H a τ z (d+3)
  set Bσ := √(physRowConst ν)*((((d+3:ℕ):ℝ)*(∑ ν',|a ν'|))^m*
        (κ1*(√(physRowConst ν^3)*EulerSum.mixedCost44 ν C*X)*(13/12*(1+N)^((12:ℝ)/13))+
          √(2*(physRowConst ν*physRowConst ν)*(13*EulerSum.mixedCost44 ν C)*(A^2*(5*(1+B)*(n:ℝ)^((9:ℝ)/10))))))
  set ex := fun t : ℝ => NormedSpace.exp (t • cSum (j:=d+3) (D)ᵀ)
  set E := fun (σ : Equiv.Perm (Fin (d+3))) (t : ℝ) => ex t
    (insJ (riseSlots σ) dd (fun _ l => energyPositionRow U⁻¹ l) (fun l => riseTenL σ dd l (x t)))
  set V := fun t => ex t ((P^m) (riseL U⁻¹ d (x t)))
  have hPc := grP_comm (n:=n) (M:=M) hν hε hs H a τ z (d+3)
  have hPe : ∀ t : ℝ,Commute (P^m) (ex t) := fun t => (commute_exp_smul hPc t).pow_left m
  have hpe : ∀ (p : Equiv.Perm (Fin (d+3))) (t : ℝ),Commute (permL p) (ex t) := fun p t =>
    commute_exp_smul (permL_cSum _ p) t
  have hpP : ∀ p : Equiv.Perm (Fin (d+3)),Commute (permL p) (P^m) := fun p => (permL_grP U H a τ z p).pow_right m
  have hV : Continuous V := (exp_cont _).clm_apply ((P^m).continuous.comp ((riseL U⁻¹ d).continuous.comp hx))
  have hE : ∀ σ,Continuous (E σ) := fun σ => rise_term_cont hν hε hs σ dd x hx
  set c0 : ℝ := -(((d:ℝ)+1)/((d+3).factorial:ℝ))
  have hVs : ∀ t,V t=c0 • ∑ σ : Equiv.Perm (Fin (d+3)),(P^m) (E σ t) := fun t => by
    have h1 := congrArg (fun T : Ten J (d+3) →L[ℝ] Ten J (d+3) => T (riseL U⁻¹ d (x t))) (hPe t).eq
    simp only [ContinuousLinearMap.mul_apply] at h1
    simp only [V,← h1,rise_sum U⁻¹ d dd (x t) (hsym t),map_smul,map_sum,E]
    rfl
  set Yint := ∫ t in (0)..N,wt t • V t
  have e1 : (fun t => wt t • descL U⁻¹ d (NormedSpace.exp (t • cSum (j:=d+3) (D)ᵀ)
      (((grP U H a τ z (d+3))^m) (riseL U⁻¹ d (x t)))))=fun t => descL U⁻¹ d (wt t • V t) :=
    funext fun t => (map_smul _ _ _).symm
  rw [e1,(descL U⁻¹ d).intervalIntegral_comp_comm ((hwt.smul hV).intervalIntegrable 0 N)]
  have hsY : ∀ p,permL p Yint=Yint := fun p => by
    rw [← (permL p).intervalIntegral_comp_comm ((hwt.smul hV).intervalIntegrable 0 N)]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [map_smul,V]
    congr 1
    have h1 := congrArg (fun T : Ten J (d+3) →L[ℝ] Ten J (d+3) => T ((P^m) (riseL U⁻¹ d (x t)))) (hpe p t).eq
    have h2 := congrArg (fun T : Ten J (d+3) →L[ℝ] Ten J (d+3) => T (riseL U⁻¹ d (x t))) (hpP p).eq
    simp only [ContinuousLinearMap.mul_apply] at h1 h2
    rw [h1,h2,permL_rise]
  have hYs : Yint=c0 • ∑ σ : Equiv.Perm (Fin (d+3)),(P^m) (∫ t in (0)..N,wt t • E σ t) := by
    have hc : ∀ σ,Continuous fun t => (P^m) (wt t • E σ t) := fun σ => (P^m).continuous.comp (hwt.smul (hE σ))
    have e2 : (fun t => wt t • V t)=fun t => c0 • ∑ σ : Equiv.Perm (Fin (d+3)),(P^m) (wt t • E σ t) :=
      funext fun t => by rw [hVs,smul_comm,Finset.smul_sum]; simp only [map_smul]
    simp only [Yint,e2]
    rw [intervalIntegral.integral_smul,intervalIntegral.integral_finset_sum fun σ _ => (hc σ).intervalIntegrable _ _]
    congr 1
    exact sum_congr rfl fun σ _ => (P^m).intervalIntegral_comp_comm (((hwt.smul (hE σ))).intervalIntegrable _ _)
  refine (desc_sym_le U⁻¹ d Yint hsY).trans ?_
  have hf : (0:ℝ)<((d+3).factorial:ℝ) := by exact_mod_cast (d+3).factorial_pos
  have hd1 : (0:ℝ) ≤ (d:ℝ)+1 := by positivity
  have hBσ : 0 ≤ Bσ := by
    have := (EulerSum.mixed_cost_pos (ν:=ν) hc).le
    have := physRowConst_nonneg ν
    have hX0 : 0 ≤ X := (norm_nonneg _).trans (hX 0 ⟨le_rfl,hN⟩)
    positivity
  have hret : ‖retL U⁻¹ d Yint‖ ≤ ((d:ℝ)+1)*Bσ := by
    rw [hYs,map_smul,map_sum,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_nonneg (div_nonneg hd1 hf.le)]
    calc ((d:ℝ)+1)/((d+3).factorial:ℝ)*‖∑ σ : Equiv.Perm (Fin (d+3)),retL U⁻¹ d ((P^m) (∫ t in (0)..N,wt t • E σ t))‖
        ≤ ((d:ℝ)+1)/((d+3).factorial:ℝ)*∑ σ : Equiv.Perm (Fin (d+3)),Bσ := by
          gcongr
          refine (norm_sum_le _ _).trans (sum_le_sum fun σ _ => ?_)
          exact ret_pow_sigma hν hε hs hn σ dd hH hτmax a τ hτ hτ' z m hc hN hκ hNB decay x hx wt hwt hw1 hw hX hA hT hTw
      _ = ((d:ℝ)+1)*Bσ := by
          rw [sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]
          field_simp
  calc (((d+3).factorial:ℝ)/((d+1).factorial:ℝ))*((d:ℝ)+1)*‖retL U⁻¹ d Yint‖
      ≤ (((d+3).factorial:ℝ)/((d+1).factorial:ℝ))*((d:ℝ)+1)*(((d:ℝ)+1)*Bσ) := by gcongr
    _ = _ := by ring

end

end SlabHeat3D
