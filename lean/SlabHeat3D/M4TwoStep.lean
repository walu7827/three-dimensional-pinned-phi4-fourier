import SlabHeat3D.M4TwoInsSlab
import SlabHeat3D.M4TwoRec
import SlabHeat3D.Read193Delay

/-!
# M4: two-leg readings through the propagation and the insertion term

growing.tex, proof of le:gr-coarse: the expanded terms of `𝒫_j` are one-leg factors
"commuting with the propagation of that interval, so it can be placed after it, and after an
additional common harmonic time `h` also after `t+h`".

`exp_read_shift`: the propagation `e^{t𝖢}` (`t≥0`) under a two-leg reading adds `t` to the
reading times. `ins_int_read`: the insertion term `∫_0^Nw e^{t𝖢}𝒫_jW(t)dt` of one level is read
at most `N·j∑_ν|a_ν|` times the readings of `W(t)` at the shifted times and translated site maps.
-/

namespace SlabHeat3D
open Matrix Finset Function FiniteMin Tensor Set
open scoped BigOperators Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
variable {ν ε : ℝ} (hν : 0<ν) (hε : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one hε hs
local notation "D" => energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs)

theorem exp_cSum_genFlow (A : Matrix J J ℝ) (t : ℝ) {j : ℕ} (W : Ten J j) :
    NormedSpace.exp (t • cSum (j:=j) A) W=WithLp.toLp 2 (genFlow (fun _ => flowMat A t) W.ofLp) := by
  have h := exp_legs A t univ W
  have e1 : (fun k : Fin j => if k ∈ (univ : Finset (Fin j)) then flowMat A t else 1)=fun _ => flowMat A t := by
    funext k; simp
  calc NormedSpace.exp (t • cSum (j:=j) A) W=
        WithLp.toLp 2 (NormedSpace.exp (t • ∑ r ∈ univ,legOp A r) W).ofLp := rfl
    _ = _ := by rw [h,e1]

/-- **The propagation under a two-leg reading** adds its time to the reading times. -/
theorem exp_read_shift {j : ℕ} (s2 : Fin 2 → Fin j) (hs2 : Injective s2) {t : ℝ} (ht : 0 ≤ t) (h : Fin 2 → ℝ)
    (p : Fin 2 → Bool) (τm : Fin 2 → I → Option I) (dd : J) (W : Ten J j) :
    ‖readML s2 hs2 (rdCol hν hε hs h p τm) (NormedSpace.exp (t • cSum (j:=j) (D)ᵀ) W)‖ ≤
      ‖readML s2 hs2 (rdCol hν hε hs (fun k => t+h k) p τm) W‖ := by
  have hu := root_symm (n:=n) (M:=M) hν zero_le_one hε hs
  rw [exp_cSum_genFlow]
  refine (readML_genFlow s2 hs2 _ _ (fun l _ => ?_) dd W).trans (le_of_eq ?_)
  · rw [← oneLeg_flowMat]; exact oneLeg_contract hu ht l
  · congr 2
    congr 1
    funext k x
    simp only [rdCol]
    rw [flowMat_transpose_mulVec,← mflow_add]

/-- **The insertion term of one level under a two-leg reading.** -/
theorem ins_int_read {j : ℕ} (s2 : Fin 2 → Fin j) (hs2 : Injective s2) {ι : Type*} [Fintype ι] {H N : ℝ}
    (hH : 0 ≤ H) (hN : 0 ≤ N) (a τ : ι → ℝ) (hτ : ∀ ν',0 ≤ H+τ ν') (z : ι → ℤ × ℤ) (h : Fin 2 → ℝ)
    (p : Fin 2 → Bool) (τm : Fin 2 → I → Option I) (dd : J) (W : ℝ → Ten J j) (hW : Continuous W)
    (wt : ℝ → ℝ) (hwt : Continuous wt) (hw1 : ∀ t ∈ Icc 0 N,|wt t| ≤ 1) {F : ℝ}
    (hF : ∀ t ∈ Icc 0 N,∀ i ν',‖readML s2 hs2 (rdCol hν hε hs (insH s2 H (τ ν') i (fun k => t+h k)) p
      (insT (n:=n) (M:=M) s2 (z ν') i τm)) (W t)‖ ≤ F) :
    ‖readML s2 hs2 (rdCol hν hε hs h p τm)
        (∫ t in (0)..N,wt t • NormedSpace.exp (t • cSum (j:=j) (D)ᵀ) (grP U H a τ z j (W t)))‖ ≤
      N*((j:ℝ)*(∑ ν',|a ν'|)*F) := by
  have hc : Continuous fun t => wt t • NormedSpace.exp (t • cSum (j:=j) (D)ᵀ) (grP U H a τ z j (W t)) :=
    hwt.smul ((exp_cont _).clm_apply ((grP U H a τ z j).continuous.comp hW))
  rw [← (readML s2 hs2 (rdCol hν hε hs h p τm)).intervalIntegral_comp_comm
    (hc.intervalIntegrable (μ:=MeasureTheory.volume) 0 N)]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=N)
    (f:=fun t => readML s2 hs2 (rdCol hν hε hs h p τm)
      (wt t • NormedSpace.exp (t • cSum (j:=j) (D)ᵀ) (grP U H a τ z j (W t)))) (C:=(j:ℝ)*(∑ ν',|a ν'|)*F) ?_
  · rw [sub_zero,abs_of_nonneg hN] at this
    rw [mul_comm N]; exact this
  intro t ht
  rw [uIoc_of_le hN] at ht
  have ht' : t ∈ Icc 0 N := ⟨ht.1.le,ht.2⟩
  simp only []
  rw [map_smul,norm_smul,Real.norm_eq_abs]
  refine (mul_le_of_le_one_left (norm_nonneg _) (hw1 t ht')).trans ?_
  refine (exp_read_shift hν hε hs s2 hs2 ht'.1 h p τm dd _).trans ?_
  refine (grP_read hν hε hs s2 hs2 hH a τ hτ z _ p τm dd (W t)).trans ?_
  calc ∑ i : Fin j,∑ ν',abs (a ν')*‖readML s2 hs2 (rdCol hν hε hs (insH s2 H (τ ν') i (fun k => t+h k)) p
        (insT (n:=n) (M:=M) s2 (z ν') i τm)) (W t)‖
      ≤ ∑ i : Fin j,∑ ν',abs (a ν')*F :=
        sum_le_sum fun i _ => sum_le_sum fun ν' _ => mul_le_mul_of_nonneg_left (hF t ht' i ν') (abs_nonneg _)
    _ = (j:ℝ)*(∑ ν',|a ν'|)*F := by
        rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← sum_mul,mul_assoc]

/-- The decay of a two-leg reading at the offset `h₀`: `(1+h₀)^{-1/20}+n^{-1/20}`
(growing.tex, proof of le:gr-identities). -/
def brk (n : ℕ) (h0 : ℝ) : ℝ := (1+h0)^(-((1:ℝ)/20))+(n:ℝ)^(-((1:ℝ)/20))

theorem brk_nonneg (n : ℕ) {h0 : ℝ} (hh : 0 ≤ h0) : 0 ≤ brk n h0 := by
  unfold brk; positivity

theorem delay_le_brk (n : ℕ) {h0 : ℝ} (hh : 0 ≤ h0) : EulerSum.delay193 h0 ≤ brk n h0 := by
  unfold brk EulerSum.delay193
  have h1 : (1:ℝ) ≤ 1+h0 := by linarith
  have := Real.rpow_le_rpow_of_exponent_le h1 (show -((1:ℝ)/13) ≤ -((1:ℝ)/20) by norm_num)
  have : (0:ℝ) ≤ (n:ℝ)^(-((1:ℝ)/20)) := by positivity
  linarith

/-- **Two-leg readings of `W` up to the time `T`**, with constant `A`: for every pair of
marked slots, every reading time `h₀≤h_k≤T`, momentum/position choice and injective site maps,
`‖D_s(h,τ)W‖≤A((1+h₀)^{-1/20}+n^{-1/20})`. -/
def TwoRd {j : ℕ} (W : Ten J j) (T A : ℝ) : Prop :=
  ∀ (s2 : Fin 2 → Fin j) (hs2 : Injective s2) (h0 : ℝ) (h : Fin 2 → ℝ),0 ≤ h0 → (∀ k,h0 ≤ h k) → (∀ k,h k ≤ T) →
    ∀ (p : Fin 2 → Bool) (τm : Fin 2 → I → Option I),(∀ k,OptInj (τm k)) →
      ‖readML s2 hs2 (rdCol hν hε hs h p τm) W‖ ≤ A*brk n h0

/-- **The insertion term of one level keeps the two-leg readings.** -/
theorem twoRd_ins (hn : 0<n) {j : ℕ} (dd : J) {ι : Type*} [Fintype ι] {H τmax T A r : ℝ}
    (hH : 0 ≤ H) (hτmax : 0 ≤ τmax) (hr : 0 ≤ r) (a τ : ι → ℝ) (hτ : ∀ ν',0 ≤ H+τ ν') (hτ' : ∀ ν',τ ν' ≤ τmax)
    (z : ι → ℤ × ℤ) (s0 b0 : ℝ) (hs0 : 0 ≤ s0) (Wf : ℝ → Ten J j) (hW : Continuous Wf)
    (hR : ∀ u ∈ Icc 0 r,TwoRd hν hε hs (Wf u) (T+n*r+H+τmax) A) :
    TwoRd hν hε hs (duh ((n:ℝ) • cSum (j:=j) (D)ᵀ-s0 • 1) (fun u => b0 • grP U H a τ z j (Wf u)) r) T
      (abs b0*(r*((j:ℝ)*(∑ ν',|a ν'|)*A))) := by
  intro s2 hs2 h0 h hh0 hh hT p τm hτm
  have hnr : (0:ℝ)<n := by exact_mod_cast hn
  rw [duh_smul,duh_harm (cSum (j:=j) (D)ᵀ) s0 hnr (f:=fun u => grP U H a τ z j (Wf u))
    ((grP U H a τ z j).continuous.comp hW) r,map_smul,map_smul,norm_smul,norm_smul,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_inv,abs_of_pos hnr]
  have hx : Continuous fun t : ℝ => Wf (r-t/n) := hW.comp (continuous_const.sub (continuous_id.div_const _))
  have key := ins_int_read hν hε hs s2 hs2 hH (by positivity : (0:ℝ) ≤ n*r) a τ hτ z h p τm dd
    (fun t => Wf (r-t/n)) hx (fun t => Real.exp (-(s0*(t/n))))
    ((continuous_const.mul (continuous_id.div_const _)).neg.rexp) (fun t ht => by
      rw [abs_of_pos (Real.exp_pos _),Real.exp_le_one_iff,neg_nonpos]
      exact mul_nonneg hs0 (div_nonneg ht.1 hnr.le)) (F:=A*brk n h0) (fun t ht i ν' => by
      have hu : r-t/n ∈ Icc 0 r := ⟨by rw [sub_nonneg,div_le_iff₀ hnr]; linarith [ht.2],
        by linarith [div_nonneg ht.1 hnr.le]⟩
      refine hR _ hu s2 hs2 h0 _ hh0 (fun k => ?_) (fun k => ?_) p _ (insT_inj s2 (z ν') i hτm)
      · simp only [insH]; split_ifs
        · linarith [hτ ν',ht.1,hh k]
        · linarith [ht.1,hh k]
      · simp only [insH]; split_ifs
        · linarith [hτ' ν',ht.2,hT k]
        · linarith [ht.2,hT k])
  calc abs b0*((n:ℝ)⁻¹*‖readML s2 hs2 (rdCol hν hε hs h p τm) (∫ t in (0)..(n*r),Real.exp (-(s0*(t/n))) •
        NormedSpace.exp (t • cSum (j:=j) (D)ᵀ) (grP U H a τ z j (Wf (r-t/n))))‖)
      ≤ abs b0*((n:ℝ)⁻¹*(n*r*((j:ℝ)*(∑ ν',|a ν'|)*(A*brk n h0)))) := by gcongr
    _ = abs b0*(r*((j:ℝ)*(∑ ν',|a ν'|)*A))*brk n h0 := by field_simp

/-- **The rise term of one level keeps the two-leg readings** (le:twoleg along the recursion):
new legs read through the integrable maximal entry, two old legs through the time-square of
the previous level. -/
theorem twoRd_rise (hn : 0<n) {d : ℕ} (dd : J) {C T A X r : ℝ} (s0 : ℝ) (hc : 0<C) (hr : 0 ≤ r) (hs0 : 0 ≤ s0)
    (hA : 0 ≤ A)
    (decay : ∀ u ∈ Icc (0:ℝ) (n*r+T),positionMaximum U U⁻¹ u≤C*(1+u)^(-((7:ℝ)/6)))
    (x : ℝ → Ten J (d+1)) (hx : Continuous x) (hsym : ∀ u,SlotSymmetric (x u).ofLp)
    (hX : ∀ u ∈ Icc 0 r,‖x u‖ ≤ X) (hR : ∀ u ∈ Icc 0 r,TwoRd hν hε hs (x u) (T+n*r) A) :
    TwoRd hν hε hs (duh ((n:ℝ) • cSum (j:=d+3) (D)ᵀ-s0 • 1) (fun u => (((n:ℝ)*ε) • riseL U⁻¹ d) (x u)) r) T
      (ε*(((d:ℝ)+1)*(Real.sqrt (physRowConst ν^3)*EulerSum.mixedCost44 ν C*X*13+
        Real.sqrt (2*(physRowConst ν*physRowConst ν)*(13*EulerSum.mixedCost44 ν C)*(n*r))*A))) := by
  intro s2 hs2 h0 h hh0 hh hT' p τm hτm
  have hnr : (0:ℝ)<n := by exact_mod_cast hn
  have e : duh ((n:ℝ) • cSum (j:=d+3) (D)ᵀ-s0 • 1) (fun u => (((n:ℝ)*ε) • riseL U⁻¹ d) (x u)) r=
      ε • ∫ t in (0)..(n*r),Real.exp (-(s0*(t/n))) •
        NormedSpace.exp (t • cSum (j:=d+3) (D)ᵀ) (riseL U⁻¹ d (x (r-t/n))) := by
    have e0 : duh ((n:ℝ) • cSum (j:=d+3) (D)ᵀ-s0 • 1) (fun u => (((n:ℝ)*ε) • riseL U⁻¹ d) (x u)) r=
        ((n:ℝ)*ε) • duh ((n:ℝ) • cSum (j:=d+3) (D)ᵀ-s0 • 1) (fun u => riseL U⁻¹ d (x u)) r := by
      rw [← duh_smul]; rfl
    refine e0.trans ?_
    rw [duh_harm (cSum (j:=d+3) (D)ᵀ) s0 hnr (f:=fun u => riseL U⁻¹ d (x u))
      ((riseL U⁻¹ d).continuous.comp hx) r,smul_smul]
    congr 1
    field_simp
  rw [e,map_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg hε,mul_assoc ε]
  refine mul_le_mul_of_nonneg_left ?_ hε
  have hx' : Continuous fun t : ℝ => x (r-t/n) := hx.comp (continuous_const.sub (continuous_id.div_const _))
  set K := 2*(physRowConst ν*physRowConst ν)*(13*EulerSum.mixedCost44 ν C)
  have hK : 0 ≤ K := by
    have := EulerSum.mixed_cost_pos (ν:=ν) hc
    have := one_le_physRowConst ν
    positivity
  have hb := brk_nonneg n hh0
  have hAb : 0 ≤ A*brk n h0 := mul_nonneg hA hb
  have hmem : ∀ t ∈ Icc (0:ℝ) (n*r),r-t/n ∈ Icc 0 r := fun t ht =>
    ⟨by rw [sub_nonneg,div_le_iff₀ hnr]; linarith [ht.2],by linarith [div_nonneg ht.1 hnr.le]⟩
  have L := level_read hν hε hs hn s2 hs2 dd hc (by positivity : (0:ℝ) ≤ n*r) hh0 h hh hT' decay p τm hτm
    (fun t => x (r-t/n)) hx' (fun t => hsym _) (fun t => Real.exp (-(s0*(t/n))))
    ((continuous_const.mul (continuous_id.div_const _)).neg.rexp) (fun t ht => by
      rw [abs_of_pos (Real.exp_pos _),Real.exp_le_one_iff,neg_nonpos]
      exact mul_nonneg hs0 (div_nonneg ht.1 hnr.le)) (X:=X) (Q:=n*r*(A*brk n h0)^2)
    (fun t ht => hX _ (hmem t ht)) (fun s' hs' => by
      have hmono := intervalIntegral.integral_mono_on (μ:=MeasureTheory.volume) (by positivity : (0:ℝ) ≤ n*r)
        ((readML_rd_cont hν hε hs (prevSlots s') (prevSlots_inj s' hs') h p τm _ hx').intervalIntegrable _ _)
        ((continuous_const (y:=(A*brk n h0)^2)).intervalIntegrable (μ:=MeasureTheory.volume) 0 (n*r)) (fun t ht => by
          have := hR _ (hmem t ht) (prevSlots s') (prevSlots_inj s' hs') h0 (fun k => t+h k) hh0 (fun k => by linarith [ht.1,hh k])
            (fun k => by linarith [ht.2,hT' k]) p τm hτm
          exact pow_le_pow_left₀ (norm_nonneg _) this 2)
      simpa [intervalIntegral.integral_const] using hmono)
  refine L.trans ?_
  have hX0 : 0 ≤ X := (norm_nonneg _).trans (hX 0 ⟨le_rfl,hr⟩)
  have hint : (∫ t in (0)..(n*r),markDecay (t+h0)) ≤ 13*brk n h0 := by
    have := EulerSum.delay193_integral (R:=n*r) (by positivity) hh0
    rw [intervalIntegral.integral_of_le (by positivity),← MeasureTheory.integral_Icc_eq_integral_Ioc]
    exact this.trans (by linarith [delay_le_brk n hh0])
  have hsq : Real.sqrt (K*(n*r*(A*brk n h0)^2))=Real.sqrt (K*(n*r))*(A*brk n h0) := by
    rw [← mul_assoc,Real.sqrt_mul (by positivity),Real.sqrt_sq hAb]
  rw [hsq]
  have hc1 : 0 ≤ Real.sqrt (physRowConst ν^3)*EulerSum.mixedCost44 ν C*X := by
    have := EulerSum.mixed_cost_pos (ν:=ν) hc
    positivity
  have hd : (0:ℝ) ≤ (d:ℝ)+1 := by positivity
  calc ((d:ℝ)+1)*(Real.sqrt (physRowConst ν^3)*EulerSum.mixedCost44 ν C*X*(∫ t in (0)..(n*r),markDecay (t+h0))+
        Real.sqrt (K*(n*r))*(A*brk n h0))
      ≤ ((d:ℝ)+1)*(Real.sqrt (physRowConst ν^3)*EulerSum.mixedCost44 ν C*X*(13*brk n h0)+
        Real.sqrt (K*(n*r))*(A*brk n h0)) := by gcongr
    _ = _ := by ring

theorem twoRd_mono {j : ℕ} {W : Ten J j} {T T' A A' : ℝ} (hT : T' ≤ T) (hA : A ≤ A') (h : TwoRd hν hε hs W T A) :
    TwoRd hν hε hs W T' A' := fun s2 hs2 h0 hh hh0 hlo hhi p τm hτm =>
  (h s2 hs2 h0 hh hh0 hlo (fun k => (hhi k).trans hT) p τm hτm).trans
    (mul_le_mul_of_nonneg_right hA (brk_nonneg n hh0))

theorem twoRd_add {j : ℕ} {W W' : Ten J j} {T A A' : ℝ} (h : TwoRd hν hε hs W T A) (h' : TwoRd hν hε hs W' T A') :
    TwoRd hν hε hs (W+W') T (A+A') := fun s2 hs2 h0 hh hh0 hlo hhi p τm hτm => by
  rw [map_add,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (h s2 hs2 h0 hh hh0 hlo hhi p τm hτm) (h' s2 hs2 h0 hh hh0 hlo hhi p τm hτm))

/-- **The first rise, from a two-leg tensor**: one old leg only, so every two-leg reading meets
a new leg and is paid by the integrable maximal entry (propagator.tex, proof of le:twoleg:
"This includes the case `l=1`"). -/
theorem twoRd_rise_one (hn : 0<n) (dd : J) {C T X r : ℝ} (s0 : ℝ) (hc : 0<C) (hr : 0 ≤ r) (hs0 : 0 ≤ s0)
    (decay : ∀ u ∈ Icc (0:ℝ) (n*r+T),positionMaximum U U⁻¹ u≤C*(1+u)^(-((7:ℝ)/6)))
    (x : ℝ → Ten J 2) (hx : Continuous x) (hsym : ∀ u,SlotSymmetric (x u).ofLp)
    (hX : ∀ u ∈ Icc 0 r,‖x u‖ ≤ X) :
    TwoRd hν hε hs (duh ((n:ℝ) • cSum (j:=4) (D)ᵀ-s0 • 1) (fun u => (((n:ℝ)*ε) • riseL U⁻¹ 1) (x u)) r) T
      (ε*(2*(Real.sqrt (physRowConst ν^3)*EulerSum.mixedCost44 ν C*X*13))) := by
  intro s2 hs2 h0 h hh0 hh hT' p τm hτm
  have hnr : (0:ℝ)<n := by exact_mod_cast hn
  have e : duh ((n:ℝ) • cSum (j:=4) (D)ᵀ-s0 • 1) (fun u => (((n:ℝ)*ε) • riseL U⁻¹ 1) (x u)) r=
      ε • ∫ t in (0)..(n*r),Real.exp (-(s0*(t/n))) •
        NormedSpace.exp (t • cSum (j:=4) (D)ᵀ) (riseL U⁻¹ 1 (x (r-t/n))) := by
    have e0 : duh ((n:ℝ) • cSum (j:=4) (D)ᵀ-s0 • 1) (fun u => (((n:ℝ)*ε) • riseL U⁻¹ 1) (x u)) r=
        ((n:ℝ)*ε) • duh ((n:ℝ) • cSum (j:=4) (D)ᵀ-s0 • 1) (fun u => riseL U⁻¹ 1 (x u)) r := by
      rw [← duh_smul]; rfl
    refine e0.trans ?_
    rw [duh_harm (cSum (j:=4) (D)ᵀ) s0 hnr (f:=fun u => riseL U⁻¹ 1 (x u))
      ((riseL U⁻¹ 1).continuous.comp hx) r,smul_smul]
    congr 1
    field_simp
  rw [e,map_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg hε,mul_assoc ε]
  refine mul_le_mul_of_nonneg_left ?_ hε
  have hx' : Continuous fun t : ℝ => x (r-t/n) := hx.comp (continuous_const.sub (continuous_id.div_const _))
  have hb := brk_nonneg n hh0
  have hmem : ∀ t ∈ Icc (0:ℝ) (n*r),r-t/n ∈ Icc 0 r := fun t ht =>
    ⟨by rw [sub_nonneg,div_le_iff₀ hnr]; linarith [ht.2],by linarith [div_nonneg ht.1 hnr.le]⟩
  have L := level_read hν hε hs hn (d:=1) s2 hs2 dd hc (by positivity : (0:ℝ) ≤ n*r) hh0 h hh hT' decay p τm hτm
    (fun t => x (r-t/n)) hx' (fun t => hsym _) (fun t => Real.exp (-(s0*(t/n))))
    ((continuous_const.mul (continuous_id.div_const _)).neg.rexp) (fun t ht => by
      rw [abs_of_pos (Real.exp_pos _),Real.exp_le_one_iff,neg_nonpos]
      exact mul_nonneg hs0 (div_nonneg ht.1 hnr.le)) (X:=X) (Q:=0)
    (fun t ht => hX _ (hmem t ht)) (fun s' hs' => absurd (hs' (Subsingleton.elim (s' 0) (s' 1))) (by decide))
  refine L.trans ?_
  have hX0 : 0 ≤ X := (norm_nonneg _).trans (hX 0 ⟨le_rfl,hr⟩)
  have hint : (∫ t in (0)..(n*r),markDecay (t+h0)) ≤ 13*brk n h0 := by
    have := EulerSum.delay193_integral (R:=n*r) (by positivity) hh0
    rw [intervalIntegral.integral_of_le (by positivity),← MeasureTheory.integral_Icc_eq_integral_Ioc]
    exact this.trans (by linarith [delay_le_brk n hh0])
  have hc1 : 0 ≤ Real.sqrt (physRowConst ν^3)*EulerSum.mixedCost44 ν C*X := by
    have := EulerSum.mixed_cost_pos (ν:=ν) hc
    positivity
  rw [mul_zero,Real.sqrt_zero,add_zero]
  calc (((1:ℕ):ℝ)+1)*(Real.sqrt (physRowConst ν^3)*EulerSum.mixedCost44 ν C*X*(∫ t in (0)..(n*r),markDecay (t+h0)))
      ≤ (((1:ℕ):ℝ)+1)*(Real.sqrt (physRowConst ν^3)*EulerSum.mixedCost44 ν C*X*(13*brk n h0)) := by gcongr
    _ = _ := by push_cast; ring

end

end SlabHeat3D
