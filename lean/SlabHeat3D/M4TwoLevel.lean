import SlabHeat3D.M4TwoOldSlab
import SlabHeat3D.M4RecSlab

/-!
# M4: le:twoleg, one level of the rise

propagator.tex, proof of le:twoleg. The rise of a symmetric input is the average of the
insertion terms `E_{σ(0,1,2)}riseTen x σ` (`rise_split`). For a two-leg reading of
`Y=∫_0^Nw(t)e^{t𝖢}𝖱x(t)dt` each term is one of the two cases of the proof:

* a marked leg is new (`two_new_slab`): per time at most `P^{3/2}Kϱ(t+h₀)‖x(t)‖`, integrable;
* both marked legs are old (`two_old_slab`): the reading of `x(t)` at the same two slots after
  the additional time `t+h`, in time-square.

`level_read`: if `‖x(t)‖≤X` and every two-leg reading of the input satisfies
`∫_0^N‖D_{s'}(t+h)x(t)‖²dt≤Q`, then
`‖D_s(h)Y‖≤(d+1)(P^{3/2}KX∫_0^Nϱ(t+h₀)dt+√(K'Q))`.
-/

namespace SlabHeat3D
open Matrix Finset Function FiniteMin Tensor intervalIntegral
open scoped BigOperators Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
variable {ν ε : ℝ} (hν : 0<ν) (hε : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one hε hs
local notation "D" => energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs)

theorem norm_readML_congr {ι : Type*} [Fintype ι] {j : ℕ} {s s' : Fin 2 → Fin j} (e : s=s') (hs1 : Injective s)
    (hs1' : Injective s') (c : Fin 2 → ι → J → ℝ) (K : Ten J j) :
    ‖readML s hs1 c K‖=‖readML s' hs1' c K‖ := by
  subst e; rfl

theorem rise_term_cont {d : ℕ} (σ : Equiv.Perm (Fin (d+3))) (dd : J) (x : ℝ → Ten J (d+1)) (hx : Continuous x) :
    Continuous fun t => NormedSpace.exp (t • cSum (j:=d+3) (D)ᵀ)
      (insJ (riseSlots σ) dd (fun _ l => energyPositionRow U⁻¹ l) (fun l => riseTenL σ dd l (x t))) := by
  refine (exp_cont _).clm_apply ?_
  unfold insJ
  exact continuous_finset_sum _ fun l _ => (ContinuousLinearMap.continuous _).comp
    ((ContinuousLinearMap.continuous _).comp ((ContinuousLinearMap.continuous _).comp
      ((riseTenL σ dd l).continuous.comp hx)))

theorem riseL_split {d : ℕ} (dd : J) (a : Ten J (d+1)) (ha : SlotSymmetric a.ofLp) :
    riseL U⁻¹ d a=(-((d:ℝ)+1)/((d+3).factorial:ℝ)) • ∑ σ : Equiv.Perm (Fin (d+3)),
      insJ (riseSlots σ) dd (fun _ l => energyPositionRow U⁻¹ l) (fun l => riseTenL σ dd l a) :=
  rise_split U⁻¹ ha dd

theorem shifted_decay_int {N h0 : ℝ} (hN : 0 ≤ N) (hh0 : 0 ≤ h0) :
    IntervalIntegrable (fun t => markDecay (t+h0)) MeasureTheory.volume 0 N := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [Set.uIcc_of_le hN]
  refine ContinuousOn.rpow_const (continuousOn_const.add (continuousOn_id.add continuousOn_const)) fun t ht => ?_
  left; linarith [ht.1]

/-- **le:twoleg, one level**: the two-leg reading of a propagated, time-averaged rise. -/
theorem level_read (hn : 0<n) {d : ℕ} (s2 : Fin 2 → Fin (d+3)) (hs2 : Injective s2) (dd : J) {C N H h0 : ℝ}
    (hc : 0<C) (hN : 0 ≤ N) (hh0 : 0 ≤ h0) (h : Fin 2 → ℝ) (hh : ∀ k,h0 ≤ h k) (hH : ∀ k,h k ≤ H)
    (decay : ∀ u ∈ Set.Icc (0:ℝ) (N+H),positionMaximum U U⁻¹ u≤C*(1+u)^(-((7:ℝ)/6)))
    (p : Fin 2 → Bool) (τm : Fin 2 → I → Option I) (hτm : ∀ k,OptInj (τm k))
    (x : ℝ → Ten J (d+1)) (hx : Continuous x) (hsym : ∀ t,SlotSymmetric (x t).ofLp)
    (wt : ℝ → ℝ) (hwt : Continuous wt) (hw1 : ∀ t ∈ Set.Icc 0 N,|wt t| ≤ 1) {X Q : ℝ}
    (hX : ∀ t ∈ Set.Icc 0 N,‖x t‖ ≤ X)
    (hQ : ∀ (s' : Fin 2 → Fin (d+1)) (hs' : Injective s'),
      ∫ t in (0)..N,‖readML s' hs' (rdCol hν hε hs (fun k => t+h k) p τm) (x t)‖^2 ≤ Q) :
    ‖readML s2 hs2 (rdCol hν hε hs h p τm)
        (∫ t in (0)..N,wt t • NormedSpace.exp (t • cSum (j:=d+3) (D)ᵀ) (riseL U⁻¹ d (x t)))‖ ≤
      ((d:ℝ)+1)*(Real.sqrt (physRowConst ν^3)*EulerSum.mixedCost44 ν C*X*(∫ t in (0)..N,markDecay (t+h0))+
        Real.sqrt (2*(physRowConst ν*physRowConst ν)*(13*EulerSum.mixedCost44 ν C)*Q)) := by
  set c := rdCol hν hε hs h p τm
  set K := 2*(physRowConst ν*physRowConst ν)*(13*EulerSum.mixedCost44 ν C)
  have hKc := EulerSum.mixed_cost_pos (ν:=ν) hc
  have hP1 := one_le_physRowConst ν
  have hK : 0 ≤ K := by positivity
  have hH0 : 0 ≤ H := (hh0.trans (hh 0)).trans (hH 0)
  have hX0 : 0 ≤ X := (norm_nonneg _).trans (hX 0 ⟨le_rfl,hN⟩)
  set V : Equiv.Perm (Fin (d+3)) → ℝ → Ten J (d+3) := fun σ t => NormedSpace.exp (t • cSum (j:=d+3) (D)ᵀ)
    (insJ (riseSlots σ) dd (fun _ l => energyPositionRow U⁻¹ l) (fun l => riseTenL σ dd l (x t)))
  have hV : ∀ σ,Continuous (V σ) := fun σ => rise_term_cont hν hε hs σ dd x hx
  set co := (-((d:ℝ)+1)/((d+3).factorial:ℝ))
  have e1 : ∀ t,wt t • NormedSpace.exp (t • cSum (j:=d+3) (D)ᵀ) (riseL U⁻¹ d (x t))=co • ∑ σ,wt t • V σ t := by
    intro t
    rw [riseL_split hν hε hs dd (x t) (hsym t),map_smul,map_sum,smul_comm,Finset.smul_sum]
  simp_rw [e1]
  rw [intervalIntegral.integral_smul,intervalIntegral.integral_finset_sum
    (fun σ _ => (hwt.smul (hV σ)).intervalIntegrable _ _),map_smul,map_sum,norm_smul]
  set Bm := Real.sqrt (physRowConst ν^3)*EulerSum.mixedCost44 ν C
  have hBm : 0 ≤ Bm := by positivity
  set B := Bm*X*(∫ t in (0)..N,markDecay (t+h0))+Real.sqrt (K*Q)
  have hint0 : 0 ≤ ∫ t in (0)..N,markDecay (t+h0) :=
    intervalIntegral.integral_nonneg hN fun t ht => (mark_decay_pos (u:=t+h0) (by linarith [ht.1])).le
  have hσ : ∀ σ,‖readML s2 hs2 c (∫ t in (0)..N,wt t • V σ t)‖ ≤ B := by
    intro σ
    by_cases hmeet : ∃ k,s2 k ∈ Set.range (riseSlots σ)
    · have hpt : ∀ t ∈ Set.Icc 0 N,‖readML s2 hs2 c (wt t • V σ t)‖ ≤ Bm*X*markDecay (t+h0) := by
        intro t ht
        have h1 := two_new_slab hν hε hs hn s2 hs2 σ dd hc ht.1 h hh0 hh
          (fun k u hu => decay u ⟨hu.1,hu.2.trans (add_le_add ht.2 (hH k))⟩) p τm hτm hmeet (x t).ofLp
        rw [← norm_readML_sq] at h1
        simp only [WithLp.toLp_ofLp] at h1
        have hr : ‖readML s2 hs2 c (V σ t)‖ ≤ Bm*markDecay (t+h0)*‖x t‖ := by
          have hb : 0 ≤ Bm*markDecay (t+h0)*‖x t‖ :=
            mul_nonneg (mul_nonneg hBm (mark_decay_pos (u:=t+h0) (by linarith [ht.1])).le) (norm_nonneg _)
          refine (pow_le_pow_iff_left₀ (norm_nonneg _) hb two_ne_zero).1 (h1.trans (le_of_eq ?_))
          simp only [Bm,mul_pow,Real.sq_sqrt (by positivity : (0:ℝ) ≤ physRowConst ν^3)]
          ring
        rw [map_smul,norm_smul,Real.norm_eq_abs]
        calc abs (wt t)*‖readML s2 hs2 c (V σ t)‖ ≤ 1*(Bm*markDecay (t+h0)*‖x t‖) :=
              mul_le_mul (hw1 t ht) hr (norm_nonneg _) zero_le_one
          _ ≤ Bm*X*markDecay (t+h0) := by
              rw [one_mul,mul_right_comm Bm X]
              exact mul_le_mul_of_nonneg_left (hX t ht)
                (mul_nonneg hBm (mark_decay_pos (u:=t+h0) (by linarith [ht.1])).le)
      rw [← (readML s2 hs2 c).intervalIntegral_comp_comm ((hwt.smul (hV σ)).intervalIntegrable _ _)]
      refine (intervalIntegral.norm_integral_le_integral_norm hN).trans ?_
      have cL : Continuous fun t => ‖readML s2 hs2 c (wt t • V σ t)‖ :=
        ((readML s2 hs2 c).continuous.comp (hwt.smul (hV σ))).norm
      refine le_trans (intervalIntegral.integral_mono_on hN (cL.intervalIntegrable _ _)
        ((shifted_decay_int hN hh0).const_mul (Bm*X)) hpt) ?_
      rw [intervalIntegral.integral_const_mul]
      have : 0 ≤ Real.sqrt (K*Q) := Real.sqrt_nonneg _
      linarith
    · push Not at hmeet
      have hold : ∀ k,∃ m,riseRest σ m=s2 k := fun k => old_slot σ (hmeet k)
      choose s2' hs2'e using hold
      have hs2' : Injective s2' := fun a b e => hs2 (by rw [← hs2'e a,← hs2'e b,e])
      have es : s2=oldSlots σ s2' := funext fun k => (hs2'e k).symm
      rw [norm_readML_congr es hs2 (oldSlots_inj σ s2' hs2')]
      have h2 := two_old_slab hν hε hs hn σ s2' hs2' dd hc hN
        (fun u hu => decay u ⟨hu.1,hu.2.trans (le_add_of_nonneg_right hH0)⟩) h p τm x hx wt hwt hw1
      have h4 := h2.trans (mul_le_mul_of_nonneg_left (hQ (prevSlots s2') (prevSlots_inj s2' hs2')) hK)
      have h5 := Real.le_sqrt_of_sq_le h4
      have : 0 ≤ Bm*X*(∫ t in (0)..N,markDecay (t+h0)) := mul_nonneg (mul_nonneg hBm hX0) hint0
      linarith
  calc ‖co‖*‖∑ σ,readML s2 hs2 c (∫ t in (0)..N,wt t • V σ t)‖ ≤ ‖co‖*∑ _σ : Equiv.Perm (Fin (d+3)),B :=
        mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum fun σ _ => hσ σ)) (norm_nonneg _)
    _ = ((d:ℝ)+1)*B := by
        rw [sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul,Real.norm_eq_abs,
          abs_div,abs_neg,abs_of_pos (by positivity : (0:ℝ)<(d:ℝ)+1),
          abs_of_pos (by positivity : (0:ℝ)<((d+3).factorial:ℝ))]
        field_simp

end

end SlabHeat3D
