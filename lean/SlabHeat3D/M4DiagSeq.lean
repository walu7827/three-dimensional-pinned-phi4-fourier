import SlabHeat3D.M4ZReadSeq
import SlabHeat3D.M4SlabCoarseSeq
import SlabHeat3D.M4GradeTrial
import SlabHeat3D.M4DiagNegl
import SlabHeat3D.M4GqCoarse
import SlabHeat3D.M4QDiagB
import SlabHeat3D.M4QRowAll

/-!
# M4: the diagonal second-order error of a middle grade along the test sequence

growing.tex, le:gr-identities, fourth line: the second-order diagonal error of the test grade,
multiplied by `n`, is negligible. Per slab (`diag_slab`) `diag_qB` and `diagQ_le` give
`n·|Q x-𝒜x-3ε𝒮x-ε²𝔐x| ≤ nε²·Gq·(√count(r_b)·tq(R,c,δ,β,|x|)+e^{-rate·r_b}|x|+ε|x|)`.
Along the test sequence (`diag_seq`) `x` is the summed level `Z_i(r)`: its readings `β` are
negligible (`zread_seq`), its size is coarse (`slabSum_coarse_seq`), the row cut is taken at
radius `r_b=⌈(log n)^2⌉`, so that the cut error is below every power of `n` while `(2R+1)^3`
stays coarse, and all grades `i<m'` are bounded by the top degree `2m'+1`.
-/

namespace SlabHeat3D.EulerSum
open Finset Matrix MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

section slab
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s

include p a s in
/-- **The diagonal second-order error of one grade, times `n`.** -/
theorem diag_slab {k : ℕ} {ρ : ℝ} {o : symmetricTensors J (k+3) →ₗ[ℂ] (Phase n M → ℂ)}
    {E : symmetricTensors J (k+3) ≃ₗ[ℂ] symmetricTensors J (k+3)}
    {q : symmetricTensors J (k+3) →ₗ[ℂ] symmetricTensors J (k+3)}
    (diag : DiagonalGradeEstimate (k:=k+2) U ν 1 ε ρ o E q) (ρp : 0 ≤ ρ)
    (sm : ε*Real.exp (2*gradeExponent ν 1*((((k+1+1+1):ℕ):ℝ)+1)^4) ≤ 1/10)
    (sm2 : forceGapCost ν*ε^2 ≤ 1)
    (sm3 : ε*Real.exp (max 0 (degreeExponent ν 1)*(((k+2:ℕ):ℝ)+1)^4) ≤ 1/10)
    (sm4 : ε*Real.exp (max 0 (degreeExponent ν 1)*(((k+1:ℕ):ℝ)+1)^4) ≤ 1/10) (e1 : ε ≤ 1)
    (x : symmetricTensors J (k+3)) (rb : ℕ) {r : ℕ} {c δ β CL : ℝ}
    (ha : RowQ U (shortChart U) r c δ) (hal : RowQ U (shortChart U*(energyDriftMatrix U)ᵀ) r c δ)
    (hi : RowQ U (shortChart U⁻¹) r c δ) (hil : RowQ U (shortChart U⁻¹*(energyDriftMatrix U)ᵀ) r c δ)
    (hL : ‖(energyDriftMatrix U)ᵀ‖ ≤ CL) (h1 : 1 ≤ CL) (βp : 0 ≤ β) (hc : 0 ≤ c) (hδ : 0 ≤ δ)
    (read : ∀ {d : ℕ} (e : MarkLayout (k+3) d) (u v : Equiv.Perm I) (i c : Bool),
      cLength (read193 ![u,v] U 0 e ![i,c] x.val) ≤ β) :
    (n:ℝ)*cLength ((q x).val-harmonicAction U x.val-(3*(ε:ℂ)) • selectedDrift U U⁻¹ x.val-
        (ε:ℂ)^2 • massShift194 (star194 U ν ε) U x.val) ≤
      ((n:ℝ)*ε^2)*(Gq ν ρ k CL*(Real.sqrt (count194 rb)*tq r c δ β (cLength x.val)+
        erate ν (2*k+6) rb*cLength x.val+ε*cLength x.val)) := by
  have d := diag_qB p a s diag ρp sm sm2 sm3 sm4 x rb ha hal hi hil hL h1 βp hc hδ read
  have vp := Real.sqrt_pos_of_pos (slab_volume_pos (n:=n) (M:=M))
  have l0 : 0 ≤ cLength x.val := by unfold cLength; exact Real.sqrt_nonneg _
  have tq0 : 0 ≤ tq r c δ β (cLength x.val) := by rw [tq_eq]; positivity
  have dq := diagQ_le p a e1 ρp k rb (div_nonneg tq0 vp.le)
    (show 0 ≤ layerSize x.val from div_nonneg l0 vp.le) h1
  have hls : layerSize x.val = cLength x.val/Real.sqrt (slabVolume n M) := rfl
  rw [hls] at dq
  have eS : Real.sqrt (count194 rb)*(tq r c δ β (cLength x.val)/Real.sqrt (slabVolume n M))+
      erate ν (2*k+6) rb*(cLength x.val/Real.sqrt (slabVolume n M))+
      ε*(cLength x.val/Real.sqrt (slabVolume n M)) =
      (Real.sqrt (count194 rb)*tq r c δ β (cLength x.val)+erate ν (2*k+6) rb*cLength x.val+
        ε*cLength x.val)/Real.sqrt (slabVolume n M) := by ring
  rw [eS] at dq
  have Y := d.trans (mul_le_mul_of_nonneg_left dq (sq_nonneg ε))
  unfold layerSize at Y
  rw [show ε^2*(Gq ν ρ k CL*((Real.sqrt (count194 rb)*tq r c δ β (cLength x.val)+
      erate ν (2*k+6) rb*cLength x.val+ε*cLength x.val)/Real.sqrt (slabVolume n M))) =
      ε^2*(Gq ν ρ k CL*(Real.sqrt (count194 rb)*tq r c δ β (cLength x.val)+
      erate ν (2*k+6) rb*cLength x.val+ε*cLength x.val))/Real.sqrt (slabVolume n M) by ring] at Y
  have Y' := (div_le_div_iff_of_pos_right vp).1 Y
  calc _ ≤ (n:ℝ)*(ε^2*(Gq ν ρ k CL*(Real.sqrt (count194 rb)*tq r c δ β (cLength x.val)+
        erate ν (2*k+6) rb*cLength x.val+ε*cLength x.val))) :=
        mul_le_mul_of_nonneg_left Y' (Nat.cast_nonneg _)
    _ = _ := by ring

end slab

section seq
open Filter Topology

variable (nS : ℕ → ℕ)

/-- **The row cut at `r_b=⌈(log n)^2⌉` is below every power of `n`.** -/
theorem negl_cut_rb (hn : Tendsto nS atTop atTop) {t L : ℝ} (ht : 0<t) (hL : 0<L) :
    Negl nS (fun j => cutErr t L (rbStar (nS j))) := by
  refine ⟨1,one_pos,?_⟩
  set G := L*(2*(2*(1+1/(t/2)))^3)
  have G0 : 0 < G := by positivity
  have hN : Tendsto (fun j => Real.log (nS j:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hn)
  filter_upwards [hN.eventually (eventually_ge_atTop (2*(2+|Real.log G|)/t+1)),npos_eventually hn]
    with j h1 h2
  set x := (nS j:ℝ)
  have x0 : 0 < x := by linarith
  set l := Real.log x
  have hl1 : 1 ≤ l := by
    have : 0 ≤ 2*(2+|Real.log G|)/t := by positivity
    linarith
  have hl2 : 2*(2+|Real.log G|)/t ≤ l := by linarith
  have hl3 : 2+|Real.log G| ≤ t*l/2 := by
    have := (div_le_iff₀ ht).1 hl2; linarith
  have rb1 : l^2 ≤ (rbStar (nS j):ℝ) := Nat.le_ceil _
  have c0 : 0 ≤ cutErr t L (rbStar (nS j)) := cutErr_nonneg ht hL.le _
  rw [abs_of_nonneg c0]
  have e : cutErr t L (rbStar (nS j)) = Real.exp (Real.log G+(-t*(rbStar (nS j):ℝ)/2)) := by
    rw [Real.exp_add,Real.exp_log G0]; unfold cutErr; simp only [G]; ring
  rw [e,Real.rpow_def_of_pos x0]
  refine Real.exp_le_exp.2 ?_
  have a1 := le_abs_self (Real.log G)
  have a2 : t*l^2/2 ≤ t*(rbStar (nS j):ℝ)/2 := by nlinarith
  have a3 : (2+|Real.log G|)*l ≤ t*l/2*l := mul_le_mul_of_nonneg_right hl3 (by linarith)
  have a4 : 0 ≤ |Real.log G| * (l-1) := mul_nonneg (abs_nonneg _) (by linarith)
  have hlx : Real.log x = l := rfl
  rw [hlx]
  nlinarith

theorem rowAllC_nonneg' {ν e : ℝ} (p : 0<ν) (e0 : 0 ≤ e) : 0 ≤ rowAllC ν e e e := by
  have d1 := drift_cost_one (ν:=ν) (zero_le_one (α:=ℝ))
  have f1 := forward_cost_one (ν:=ν) (zero_le_one (α:=ℝ))
  have K0 : 0 ≤ max (forwardCost ν 1) (1+1/ν) := le_trans (by positivity) (le_max_right _ _)
  have hE0 := rowAllE_nonneg p e0
  unfold rowAllC rowC
  have : 0 ≤ forwardCost ν 1 := by linarith
  positivity

theorem rowAllD_nonneg' {ν e : ℝ} (p : 0<ν) (e0 : 0 ≤ e) : 0 ≤ rowAllD ν e e e := by
  have d1 := drift_cost_one (ν:=ν) (zero_le_one (α:=ℝ))
  have f1 := forward_cost_one (ν:=ν) (zero_le_one (α:=ℝ))
  have K0 : 0 ≤ max (forwardCost ν 1) (1+1/ν) := le_trans (by positivity) (le_max_right _ _)
  have hE0 := rowAllE_nonneg p e0
  unfold rowAllD
  have : 0 ≤ forwardCost ν 1 := by linarith
  have : 0 ≤ driftCost ν 1 := by linarith
  positivity

theorem exp_mono_le {A a x X : ℝ} (ha : 0 ≤ a) (haA : a ≤ A) (hx : 0 ≤ x) (hxX : x ≤ X) :
    Real.exp (a*x^4) ≤ Real.exp (A*X^4) := by
  refine Real.exp_le_exp.2 ?_
  have h4 := pow_le_pow_left₀ hx hxX 4
  have : 0 ≤ x^4 := by positivity
  nlinarith

end seq
end
end SlabHeat3D.EulerSum

namespace SlabHeat3D
open Filter Topology Finset EulerSum Set Matrix Tensor FiniteMin
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

/-- **The diagonal second-order error of the middle grades is negligible along the sequence.**
growing.tex, le:gr-identities, fourth line, for the summed levels `Z_i(r)` of the trial
(`grade_trial`, first error). -/
theorem diag_seq (nS MS : ℕ → ℕ) [∀ k,NeZero (MS k)] (εS : ℕ → ℝ)
    (hn : Tendsto nS atTop atTop) {aM : ℝ} (haM : 0<aM) (hM : ∀ k,aM*(nS k:ℝ) ≤ MS k)
    (hε0 : ∀ k,0 ≤ εS k) (hs : ∀ k,3*εS k<(1:ℝ)^4) (hε : Tendsto εS atTop (𝓝 0)) {ℓ : ℝ}
    (hnε : Tendsto (fun k => (nS k:ℝ)*εS k^2) atTop (𝓝 ℓ))
    {C0 : ℝ} (hC0 : 0 ≤ C0) (hco : Coarse nS (fun k => Tst (nS k)^C0))
    (ι : ℕ → Type) [hι : ∀ k,Fintype (ι k)] (a τ : ∀ k,ι k → ℝ) (z : ∀ k,ι k → ℤ × ℤ)
    (hdat : ∀ᶠ k in atTop,TstarProps 1 C0 (nS k) (a k) (τ k) (z k)) {Cd : ℝ} (hCd : 0 ≤ Cd) :
    ∃ βD : ℕ → ℝ,Negl nS βD ∧ (∀ k,0 ≤ βD k) ∧ ∀ᶠ k in atTop,
      ∀ C : Matrix (SlabCoord (Site (nS k) (MS k))) (SlabCoord (Site (nS k) (MS k))) ℝ,
      ∀ (hχ : Continuous (testChi (testB (nS k)))),
      SlotSymmetric (matSlot C) → ‖(WithLp.toLp 2 (matSlot C) : Ten (SlabCoord (Site (nS k) (MS k))) 2)‖=1 →
      ∀ i < mTest (nS k),∀ r ∈ Icc 0 (testB (nS k)),
      ∀ (ρ : ℝ) (O : symmetricTensors (SlabCoord (Site (nS k) (MS k))) (2*(i+1)+1+1) →ₗ[ℂ] (Phase (nS k) (MS k) → ℂ))
        (E : symmetricTensors (SlabCoord (Site (nS k) (MS k))) (2*(i+1)+1+1) ≃ₗ[ℂ]
          symmetricTensors (SlabCoord (Site (nS k) (MS k))) (2*(i+1)+1+1))
        (Q : symmetricTensors (SlabCoord (Site (nS k) (MS k))) (2*(i+1)+1+1) →ₗ[ℂ]
          symmetricTensors (SlabCoord (Site (nS k) (MS k))) (2*(i+1)+1+1)),
      DiagonalGradeEstimate (hartreeEnergyRoot (nS k) (MS k) one_pos zero_le_one (hε0 k) (hs k)) 1 1 (εS k) ρ O E Q →
      0 ≤ ρ → ρ ≤ Real.exp (Cd*((mTest (nS k)+3:ℕ):ℝ)^4) →
      (nS k:ℝ)*cLength ((Q (symC _ (sym_of_fixed (zTTr_fixed (hε0 k) (hs k) ((nS k:ℝ)*εS k^2) (Tst (nS k)^C0)
          (scTest (nS k)) (a k) (τ k) (z k) (testChi (testB (nS k))) C hχ (Pstar (nS k)) i r)))).val-
        harmonicAction (hartreeEnergyRoot (nS k) (MS k) one_pos zero_le_one (hε0 k) (hs k))
          (symC _ (sym_of_fixed (zTTr_fixed (hε0 k) (hs k) ((nS k:ℝ)*εS k^2) (Tst (nS k)^C0)
          (scTest (nS k)) (a k) (τ k) (z k) (testChi (testB (nS k))) C hχ (Pstar (nS k)) i r))).val-
        ((3*εS k:ℝ):ℂ) • selectedDrift (hartreeEnergyRoot (nS k) (MS k) one_pos zero_le_one (hε0 k) (hs k))
          (hartreeEnergyRoot (nS k) (MS k) one_pos zero_le_one (hε0 k) (hs k))⁻¹
          (symC _ (sym_of_fixed (zTTr_fixed (hε0 k) (hs k) ((nS k:ℝ)*εS k^2) (Tst (nS k)^C0)
          (scTest (nS k)) (a k) (τ k) (z k) (testChi (testB (nS k))) C hχ (Pstar (nS k)) i r))).val-
        ((εS k^2:ℝ):ℂ) • (symC _ (cSum_zTTr_sym (hε0 k) (hs k) ((nS k:ℝ)*εS k^2) (Tst (nS k)^C0)
          (scTest (nS k)) (a k) (τ k) (z k) (testChi (testB (nS k))) C hχ (Pstar (nS k)) r i
          (-(star194 (hartreeEnergyRoot (nS k) (MS k) one_pos zero_le_one (hε0 k) (hs k)) 1 (εS k)*
            (energyDriftMatrix (hartreeEnergyRoot (nS k) (MS k) one_pos zero_le_one (hε0 k) (hs k)))ᵀ)))).val) ≤
        βD k := by
  classical
  obtain ⟨ℓ1,hℓ1⟩ := hnε.bddAbove_range
  have hnε1 : ∀ k,(nS k:ℝ)*εS k^2 ≤ ℓ1 := fun k => hℓ1 ⟨k,rfl⟩
  have hℓ10 : 0 ≤ ℓ1 := (by positivity : (0:ℝ) ≤ (nS 0:ℝ)*εS 0^2).trans (hnε1 0)
  have hεN : Negl nS εS := negl_eps hn hℓ10 hnε1
  obtain ⟨t,ht,L,hL,hrow⟩ := rowq_exp (one_pos (α:=ℝ))
  obtain ⟨βS,hβN,hβ0,hβev⟩ := zread_seq one_pos nS MS εS hn haM hM hε0 hs hε hnε hC0 hco ι a τ z hdat
  obtain ⟨FS,hFc,hF0,hFev⟩ := slabSum_coarse_seq one_pos nS MS εS hn haM hM hε0 hs hε hnε hC0 hco ι a τ z hdat
  -- constants
  set CL : ℝ := driftCost 1 1 with hCLd
  have CL1 : 1 ≤ CL := drift_cost_one zero_le_one
  set E0 : ℝ := cutErr t L 0 with hE0d
  have hE00 : 0 ≤ E0 := cutErr_nonneg ht hL.le 0
  set cm : ℝ := rowCmax 1 E0 with hcmd
  set dm : ℝ := rowDc 1 E0 with hdmd
  set Aexp : ℝ := 2*gradeExponent 1 1 with hAd
  have hgE : 0 ≤ gradeExponent (1:ℝ) 1 := by unfold gradeExponent; positivity
  have hA0 : 0 ≤ Aexp := by positivity
  -- sequences
  set Kk : ℕ → ℕ := fun k => 2*mTest (nS k)+1 with hKd
  set rr : ℕ → ℕ := fun k => rbStar (nS k) with hrrd
  set Rk : ℕ → ℕ := fun k => rr k+rr k+(rr k+rr k) with hRd
  set ek : ℕ → ℝ := fun k => cutErr t L (rr k) with hekd
  set ρm : ℕ → ℝ := fun k => Real.exp (Cd*((mTest (nS k)+3:ℕ):ℝ)^4) with hρmd
  set Gm : ℕ → ℝ := fun k => (1+ρm k)*CL*Real.exp (gqE 1*((Kk k:ℝ)+4)^4) with hGmd
  set br : ℕ → ℝ := fun k => Real.sqrt (count194 (rbStar (nS k)))*(2*cm^2*(2*(Rk k:ℝ)+1)^3*βS k+
      2*cm*(dm*ek k)*FS k)+erate 1 (2*Kk k+6) (rbStar (nS k))*FS k+εS k*FS k with hbrd
  refine ⟨fun k => |ℓ1*Gm k*br k|,?_,fun k => abs_nonneg _,?_⟩
  · -- negligibility
    have hmT : ∀ k,(mTest (nS k):ℝ)+4 ≤ mStar (nS k) := fun k => by exact_mod_cast mTest_le (nS k)
    have cρ : Coarse nS ρm := (coarse_mStar_exp nS hn hCd).mono (Eventually.of_forall fun k => by
      rw [abs_of_pos (Real.exp_pos _),abs_of_pos (Real.exp_pos _)]
      refine exp_mono_le hCd le_rfl (Nat.cast_nonneg _) ?_
      have := hmT k; push_cast; linarith)
    have cE : Coarse nS (fun k => Real.exp (gqE 1*((Kk k:ℝ)+4)^4)) :=
      (coarse_mStar_exp nS hn (show 0 ≤ gqE 1*16 by have := gqE_nonneg (ν:=1) one_pos; positivity)).mono
        (Eventually.of_forall fun k => by
          rw [abs_of_pos (Real.exp_pos _),abs_of_pos (Real.exp_pos _)]
          refine Real.exp_le_exp.2 ?_
          have g0 := gqE_nonneg (ν:=1) one_pos
          have h1 : (0:ℝ) ≤ (Kk k:ℝ)+4 := by positivity
          have h2 : (Kk k:ℝ)+4 ≤ 2*((mStar (nS k):ℝ)+1) := by
            have := hmT k; simp only [hKd]; push_cast; linarith
          have h4 := pow_le_pow_left₀ h1 h2 4
          have : (2*((mStar (nS k):ℝ)+1))^4 = 16*((mStar (nS k):ℝ)+1)^4 := by ring
          rw [this] at h4
          nlinarith)
    have cG : Coarse nS (fun k => ℓ1*Gm k) :=
      (Coarse.const hn ℓ1).mul hn ((((Coarse.const hn 1).add hn cρ).mul hn (Coarse.const hn CL)).mul hn cE)
    have cR : Coarse nS (fun k => (2*(Rk k:ℝ)+1)^3) := by
      have hg : Coarse nS (fun k => (8*(Real.log (nS k)^2+1)+1)^3) :=
        ((((Coarse.const hn 8).mul hn ((coarse_logpow nS hn 2).add hn (Coarse.const hn 1))).add hn
          (Coarse.const hn 1)).pow hn 3)
      refine hg.mono (Eventually.of_forall fun k => ?_)
      have r1 := rbStar_le (nS k)
      have l0 : 0 ≤ Real.log (nS k:ℝ)^2 := sq_nonneg _
      have h0 : (0:ℝ) ≤ 2*(Rk k:ℝ)+1 := by positivity
      have h1 : 2*(Rk k:ℝ)+1 ≤ 8*(Real.log (nS k)^2+1)+1 := by
        simp only [hRd,hrrd]; push_cast; linarith
      rw [abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ h0 h1 3
    have hsq := coarse_sqrt_count nS hn
    have N1 : Negl nS (fun k => Real.sqrt (count194 (rbStar (nS k)))*(2*cm^2*(2*(Rk k:ℝ)+1)^3*βS k)) :=
      (hβN.mul_coarse hn (hsq.mul hn ((Coarse.const hn (2*cm^2)).mul hn cR))).mono
        (Eventually.of_forall fun k => le_of_eq (by ring_nf))
    have N2 : Negl nS (fun k => Real.sqrt (count194 (rbStar (nS k)))*(2*cm*(dm*ek k)*FS k)) :=
      ((negl_cut_rb nS hn ht hL).mul_coarse hn (hsq.mul hn ((Coarse.const hn (2*cm*dm)).mul hn hFc))).mono
        (Eventually.of_forall fun k => le_of_eq (by simp only [hekd,hrrd]; ring_nf))
    have N3 : Negl nS (fun k => erate 1 (2*Kk k+6) (rbStar (nS k))*FS k) :=
      (negl_erate' nS hn one_pos Kk (A:=2) (Eventually.of_forall fun k => by
        have := hmT k; simp only [hKd]; push_cast; linarith)).mul_coarse hn hFc
    have N4 : Negl nS (fun k => εS k*FS k) := hεN.mul_coarse hn hFc
    have Nbr : Negl nS br := (((N1.add hn N2).add hn N3).add hn N4).mono
      (Eventually.of_forall fun k => le_of_eq (by simp only [hbrd]; ring_nf))
    exact (Nbr.mul_coarse hn cG).mono (Eventually.of_forall fun k => by
      rw [abs_abs]; exact le_of_eq (by ring_nf))
  · -- the bound
    have hεE : Negl nS (fun k => εS k*Real.exp (Aexp*((Kk k:ℝ)+4)^4)) := by
      refine hεN.mul_coarse hn ((coarse_mStar_exp nS hn (show 0 ≤ Aexp*16 by positivity)).mono
        (Eventually.of_forall fun k => ?_))
      rw [abs_of_pos (Real.exp_pos _),abs_of_pos (Real.exp_pos _)]
      refine Real.exp_le_exp.2 ?_
      have h1 : (0:ℝ) ≤ (Kk k:ℝ)+4 := by positivity
      have h2 : (Kk k:ℝ)+4 ≤ 2*((mStar (nS k):ℝ)+1) := by
        have : (mTest (nS k):ℝ)+4 ≤ mStar (nS k) := by exact_mod_cast mTest_le (nS k)
        simp only [hKd]; push_cast; linarith
      have h4 := pow_le_pow_left₀ h1 h2 4
      have : (2*((mStar (nS k):ℝ)+1))^4 = 16*((mStar (nS k):ℝ)+1)^4 := by ring
      rw [this] at h4
      nlinarith
    have ev1 := (hεE.tendsto hn).eventually (eventually_le_nhds (show (0:ℝ) < 1/10 by norm_num))
    have ev2 := hε.eventually (eventually_le_nhds (show (0:ℝ) < 1 by norm_num))
    have hε2 : Tendsto (fun k => forceGapCost 1*εS k^2) atTop (𝓝 0) := by
      simpa using (hε.pow 2).const_mul (forceGapCost 1)
    have ev3 := hε2.eventually (eventually_le_nhds (show (0:ℝ) < 1 by norm_num))
    filter_upwards [hβev,hFev,ev1,ev2,ev3] with k hβk hFk h1k h2k h3k
    intro C hχ hCs hC1 i hi r hr ρ O E Q hD hρ0 hρ
    -- the slab objects
    set U := hartreeEnergyRoot (nS k) (MS k) one_pos zero_le_one (hε0 k) (hs k) with hUd
    have hZ := zTTr_fixed (hε0 k) (hs k) ((nS k:ℝ)*εS k^2) (Tst (nS k)^C0)
          (scTest (nS k)) (a k) (τ k) (z k) (testChi (testB (nS k))) C hχ (Pstar (nS k)) i r
    set Z := zTTr (hε0 k) (hs k) ((nS k:ℝ)*εS k^2) (Tst (nS k)^C0)
          (scTest (nS k)) (a k) (τ k) (z k) (testChi (testB (nS k))) C (Pstar (nS k)) i r with hZd
    have hF := hFk (WithLp.toLp 2 (matSlot C)) hCs hC1 i hi.le r hr
    have hFZ : ‖Z‖ ≤ FS k := by
      have : 0 ≤ Real.sqrt (nS k)*‖cSum (j:=2*i+4) (energyDriftMatrix U)ᵀ Z‖ := by positivity
      exact le_trans (le_add_of_nonneg_right this) hF
    -- rows
    obtain ⟨ra,ral,ri,ril⟩ := hrow (nS k) (MS k) (hε0 k) (hs k) (rr k)
    have e0 : 0 ≤ ek k := cutErr_nonneg ht hL.le _
    have eE : ek k ≤ E0 := cutErr_le_zero ht hL.le _
    have hc0 := rowAllC_nonneg' (ν:=1) one_pos e0
    have hd0 := rowAllD_nonneg' (ν:=1) one_pos e0
    have hcm := rowAllC_le (ν:=1) one_pos e0 eE
    have hdm := rowAllD_le (ν:=1) one_pos e0 eE
    have hLn : ‖(energyDriftMatrix U)ᵀ‖ ≤ CL := by
      rw [transpose_norm192]
      exact op192 (zero_le_one.trans CL1) (energy_drift_bound one_pos zero_le_one (hε0 k) (hs k))
    -- small conditions
    have hKi : ((2*i+1+4:ℕ):ℝ) ≤ (Kk k:ℝ)+4 := by
      simp only [hKd]; push_cast
      have : (i:ℝ)+1 ≤ mTest (nS k) := by exact_mod_cast hi
      linarith
    have sml : ∀ a' : ℝ,0 ≤ a' → a' ≤ Aexp → ∀ j : ℕ,j ≤ 2*i+1+4 →
        εS k*Real.exp (a'*((j:ℝ))^4) ≤ 1/10 := fun a' ha' haA j hj => by
      refine le_trans (mul_le_mul_of_nonneg_left (exp_mono_le ha' haA (Nat.cast_nonneg _)
        ((show (j:ℝ) ≤ ((2*i+1+4:ℕ):ℝ) by exact_mod_cast hj).trans hKi)) (hε0 k)) ?_
      have := le_abs_self (εS k*Real.exp (Aexp*((Kk k:ℝ)+4)^4))
      linarith
    have dm0 : max 0 (degreeExponent (1:ℝ) 1) ≤ Aexp := by
      simp only [hAd]; unfold gradeExponent; have := le_max_left 0 (degreeExponent (1:ℝ) 1); linarith
    have sm : εS k*Real.exp (2*gradeExponent 1 1*((((2*i+1+1+1+1):ℕ):ℝ)+1)^4) ≤ 1/10 := by
      have := sml (2*gradeExponent 1 1) (by positivity) le_rfl (2*i+1+1+1+1+1) (by omega)
      convert this using 4; push_cast; ring
    have sm3 : εS k*Real.exp (max 0 (degreeExponent 1 1)*(((2*i+1+2:ℕ):ℝ)+1)^4) ≤ 1/10 := by
      have := sml _ (le_max_left _ _) dm0 (2*i+1+2+1) (by omega)
      convert this using 4; push_cast; ring
    have sm4 : εS k*Real.exp (max 0 (degreeExponent 1 1)*(((2*i+1+1:ℕ):ℝ)+1)^4) ≤ 1/10 := by
      have := sml _ (le_max_left _ _) dm0 (2*i+1+1+1) (by omega)
      convert this using 4; push_cast; ring
    -- the slab estimate
    have key := diag_slab (ν:=1) one_pos (hε0 k) (hs k) (k:=2*i+1) hD hρ0 sm h3k sm3 sm4 h2k
      (symC _ (sym_of_fixed hZ)) (rbStar (nS k)) ra ral ri ril hLn CL1 (hβ0 k) hc0 hd0
      (fun {_} e u v ic c => hβk (WithLp.toLp 2 (matSlot C)) hCs hC1 i hi.le r hr hZ e u v ic c)
    have hm := mass_cSum (star194 U 1 (εS k)) U Z
    have e1 : (symC _ (cSum_zTTr_sym (hε0 k) (hs k) ((nS k:ℝ)*εS k^2) (Tst (nS k)^C0)
          (scTest (nS k)) (a k) (τ k) (z k) (testChi (testB (nS k))) C hχ (Pstar (nS k)) r i
          (-(star194 U 1 (εS k)*(energyDriftMatrix U)ᵀ)))).val =
        massShift194 (star194 U 1 (εS k)) U (symC _ (sym_of_fixed hZ)).val := hm.symm
    have e2 : ((3*εS k:ℝ):ℂ) = 3*((εS k:ℝ):ℂ) := by push_cast; ring
    have e3 : ((εS k^2:ℝ):ℂ) = ((εS k:ℝ):ℂ)^2 := by push_cast; ring
    rw [e1,e2,e3]
    refine key.trans ?_
    -- the uniform bound
    have hl : cLength (symC _ (sym_of_fixed hZ)).val ≤ FS k := by
      rw [show (symC _ (sym_of_fixed hZ)).val = cSlots Z.ofLp from rfl,cLength_cSlots]; exact hFZ
    have l0 : 0 ≤ cLength (symC _ (sym_of_fixed hZ)).val := by unfold cLength; exact Real.sqrt_nonneg _
    set l := cLength (symC _ (sym_of_fixed hZ)).val
    have hG0 := Gq_nonneg (ν:=1) (CL:=CL) one_pos hρ0 (by linarith) (2*i+1)
    have hGle : Gq 1 ρ (2*i+1) CL ≤ Gm k := by
      refine (Gq_le_exp one_pos hρ0 CL1 (2*i+1)).trans ?_
      simp only [hGmd]
      have g0 := gqE_nonneg (ν:=1) one_pos
      refine mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
        (exp_mono_le g0 le_rfl (by positivity) (by push_cast at hKi ⊢; linarith)) (Real.exp_pos _).le
        (by have := (Real.exp_pos (Cd*((mTest (nS k)+3:ℕ):ℝ)^4)).le; positivity)
    have htq : tq (Rk k) (rowAllC 1 (ek k) (ek k) (ek k)) (rowAllD 1 (ek k) (ek k) (ek k)) (βS k) l ≤
        2*cm^2*(2*(Rk k:ℝ)+1)^3*βS k+2*cm*(dm*ek k)*FS k := by
      rw [tq_eq]
      have c2 : (rowAllC 1 (ek k) (ek k) (ek k))^2 ≤ cm^2 := pow_le_pow_left₀ hc0 hcm 2
      have a1 : 2*(rowAllC 1 (ek k) (ek k) (ek k))^2*(2*(Rk k:ℝ)+1)^3*βS k ≤ 2*cm^2*(2*(Rk k:ℝ)+1)^3*βS k := by
        have : 0 ≤ (2*(Rk k:ℝ)+1)^3*βS k := by have := hβ0 k; positivity
        nlinarith
      have a2 : 2*rowAllC 1 (ek k) (ek k) (ek k)*rowAllD 1 (ek k) (ek k) (ek k)*l ≤ 2*cm*(dm*ek k)*FS k := by
        have b1 := mul_le_mul hcm hdm hd0 (hc0.trans hcm)
        have b2 := mul_le_mul b1 hl l0 (mul_nonneg (hc0.trans hcm) (hd0.trans hdm))
        nlinarith
      linarith
    have her : erate 1 (2*(2*i+1)+6) (rbStar (nS k)) ≤ erate 1 (2*Kk k+6) (rbStar (nS k)) :=
      erate_mono one_pos (show 2*(2*i+1)+6 ≤ 2*(2*mTest (nS k)+1)+6 by omega) _
    have hbrk : Real.sqrt (count194 (rbStar (nS k)))*tq (Rk k) (rowAllC 1 (ek k) (ek k) (ek k))
        (rowAllD 1 (ek k) (ek k) (ek k)) (βS k) l+erate 1 (2*(2*i+1)+6) (rbStar (nS k))*l+εS k*l ≤ br k := by
      simp only [hbrd]
      have s0 := Real.sqrt_nonneg (count194 (rbStar (nS k)) : ℝ)
      have er0 : 0 ≤ erate 1 (2*(2*i+1)+6) (rbStar (nS k)) := (Real.exp_pos _).le
      have t1 := mul_le_mul_of_nonneg_left htq s0
      have t2 := mul_le_mul her hl l0 ((Real.exp_pos _).le)
      have t3 := mul_le_mul_of_nonneg_left hl (hε0 k)
      linarith
    have hb0 : 0 ≤ Real.sqrt (count194 (rbStar (nS k)))*tq (Rk k) (rowAllC 1 (ek k) (ek k) (ek k))
        (rowAllD 1 (ek k) (ek k) (ek k)) (βS k) l+erate 1 (2*(2*i+1)+6) (rbStar (nS k))*l+εS k*l := by
      have := hβ0 k
      rw [tq_eq]; have : 0 ≤ erate 1 (2*(2*i+1)+6) (rbStar (nS k)) := (Real.exp_pos _).le
      have := hε0 k; positivity
    have hn0 : 0 ≤ (nS k:ℝ)*εS k^2 := by positivity
    calc _ ≤ ℓ1*(Gm k*br k) := mul_le_mul (hnε1 k) (mul_le_mul hGle hbrk hb0 (hG0.trans hGle)) (by positivity) hℓ10
      _ = ℓ1*Gm k*br k := by ring
      _ ≤ |ℓ1*Gm k*br k| := le_abs_self _

end
end SlabHeat3D
