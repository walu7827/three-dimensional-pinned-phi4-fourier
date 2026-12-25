import SlabHeat3D.M4TrialSlab
import SlabHeat3D.M4PolResGrade

/-!
# M4: the level remainder split into its four readings

technical.tex/growing.tex: level `i` of the read trial (`trial_slab`) is the reading of
`Y_i=(n𝖢-s_i)Z_i+b_0𝒫(Z_i-Z_{i,P_*})`, minus `n` times the diagonal block `Q`, plus the
descent. By linearity it is `j!` times
`n[⟨h,E𝖢Z⟩-⟨h,EQZ⟩]` (diagonal, le:gr-identities line 4),
`-s_i⟨h,EZ⟩` (artificial damping), `b_0⟨h,E𝒫(Z-Z_{P_*})⟩` (insertions), plus the descent
(`level_split`).
-/

namespace SlabHeat3D
open Finset MeasureTheory FiniteMin Matrix Tensor
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)

omit [NeZero M] in
theorem symC_lin3 {d : ℕ} {a b c : SlotArray J (d+1)} (ha : SlotSymmetric a) (hb : SlotSymmetric b)
    (hc : SlotSymmetric c) (α β γ : ℝ) (habc : SlotSymmetric (α • a-β • b+γ • c)) :
    symC (α • a-β • b+γ • c) habc=(α:ℂ) • symC a ha-(β:ℂ) • symC b hb+(γ:ℂ) • symC c hc := by
  apply Subtype.ext; funext t
  simp [symC,cSlots]

omit [NeZero M] in
theorem re_lin3 {ι : Type*} [Fintype ι] (h : ι → ℝ) (u v w : ι → ℂ) (α β γ : ℝ) :
    (∑ t,h t*(((α:ℂ) • u-(β:ℂ) • v+(γ:ℂ) • w) t).re)=
      α*(∑ t,h t*(u t).re)-β*(∑ t,h t*(v t).re)+γ*∑ t,h t*(w t).re := by
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Complex.add_re,Complex.sub_re,
    Complex.re_ofReal_mul,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,mul_sum]
  congr 1; congr 1
  all_goals exact sum_congr rfl fun _ _ => by ring

variable {ε : ℝ} (hε : 0≤ε) (hs : 3*ε<(1:ℝ)^4)
local notation "U" => hartreeEnergyRoot n M one_pos zero_le_one hε hs
local notation "D" => energyDriftMatrix (hartreeEnergyRoot n M one_pos zero_le_one hε hs)

set_option maxHeartbeats 4000000 in
/-- **Level `i` of the read trial in four readings.** -/
theorem level_split (b0 Hh : ℝ) (sc : ℕ → ℝ) {ι : Type*} [Fintype ι] (a τ : ι → ℝ) (z : ι → ℤ × ℤ)
    (χ : ℝ → ℝ) (C : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) (hχ : Continuous χ) (P : ℕ) (r : ℝ)
    (Eg : ∀ k,symmetricTensors J (2*k+1+1) ≃ₗ[ℂ] symmetricTensors J (2*k+1+1))
    (Qg : ∀ k,symmetricTensors J (2*k+1+1) →ₗ[ℂ] symmetricTensors J (2*k+1+1))
    (h : ∀ k,SlotArray J (2*k+2)) (i : ℕ) :
    let Z := zTTr hε hs b0 Hh sc a τ z χ C P i r
    let G := grP (U) Hh a τ z (2*i+4) (Z-recSlab (U) (U)⁻¹ ε b0 Hh sc a τ z χ (src0Tr hε hs C) i P r)
    let hZ : SlotSymmetric Z.ofLp := sym_of_fixed (zTTr_fixed hε hs b0 Hh sc a τ z χ C hχ P i r)
    let hCZ : SlotSymmetric (cSum (j:=2*i+4) (D)ᵀ Z).ofLp := sym_of_fixed fun p => by
      rw [← ContinuousLinearMap.mul_apply,(permL_cSum _ p).eq,ContinuousLinearMap.mul_apply,
        zTTr_fixed hε hs b0 Hh sc a τ z χ C hχ]
    let hG : SlotSymmetric G.ofLp := sym_of_fixed fun p => by
      rw [← ContinuousLinearMap.mul_apply,(permL_grP _ _ _ _ _ p).eq,ContinuousLinearMap.mul_apply,map_sub,
        zTTr_fixed hε hs b0 Hh sc a τ z χ C hχ,rec_slab_symm _ _ _ _ _ _ _ _ _ hχ _ (src0Tr_fixed hε hs C) i P r p]
    let jf : ℝ := ((2*(i+1)+2).factorial:ℝ)
    levelRd (ε:=ε) Eg Qg (U)⁻¹ (fun i => (zTTr hε hs b0 Hh sc a τ z χ C P i r).ofLp)
        (fun i => (yTTr hε hs b0 Hh sc a τ z χ C P i r).ofLp)
        (fun i => sym_of_fixed (zTTr_fixed hε hs b0 Hh sc a τ z χ C hχ P i r))
        (fun i => sym_of_fixed (yTTr_fixed hε hs b0 Hh sc a τ z χ C hχ P i r)) h i=
      jf*((n:ℝ)*((∑ t,h (i+1) t*((Eg (i+1) (symC _ hCZ)).val t).re)-
          ∑ t,h (i+1) t*((Eg (i+1) (Qg (i+1) (symC _ hZ))).val t).re))-
      jf*(sc i*∑ t,h (i+1) t*((Eg (i+1) (symC _ hZ)).val t).re)+
      jf*(b0*∑ t,h (i+1) t*((Eg (i+1) (symC _ hG)).val t).re)+
      (n:ℝ)*ε*(jf*∑ t,slotRaise (U)⁻¹ (h i) t*((Eg (i+1) (symC _ hZ)).val t).re) := by
  intro Z G hZ hCZ hG jf
  have hY := sym_of_fixed (yTTr_fixed hε hs b0 Hh sc a τ z χ C hχ P i r)
  have ey : (yTTr hε hs b0 Hh sc a τ z χ C P i r).ofLp=
      (n:ℝ) • (cSum (j:=2*i+4) (D)ᵀ Z).ofLp-sc i • Z.ofLp+b0 • G.ofLp := rfl
  have e1 : symC _ hY=((n:ℝ):ℂ) • symC _ hCZ-(sc i:ℂ) • symC _ hZ+(b0:ℂ) • symC _ hG := by
    have := symC_lin3 hCZ hZ hG (n:ℝ) (sc i) b0 (by rw [← ey]; exact hY)
    rw [← this]; apply Subtype.ext; funext t; simp only [symC,cSlots]; rw [ey]
  simp only [levelRd]
  rw [e1,map_add,map_sub,map_smul,map_smul,map_smul]
  have e2 := re_lin3 (h (i+1)) (Eg (i+1) (symC _ hCZ)).val (Eg (i+1) (symC _ hZ)).val (Eg (i+1) (symC _ hG)).val
    (n:ℝ) (sc i) b0
  simp only [Submodule.coe_add,Submodule.coe_sub,Submodule.coe_smul_of_tower] at e2 ⊢
  rw [e2]
  ring

end
end SlabHeat3D
