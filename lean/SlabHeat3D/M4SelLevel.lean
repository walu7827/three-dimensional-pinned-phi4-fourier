import SlabHeat3D.M4SelRead

/-!
# M4: the selected drift of a rise level

growing.tex, proof of le:gr-identities, the term `3nεj!⟨h,E𝖯Z_i⟩`: a rise level solves
`Z=duh(n𝖢-s,nε𝖱Y+g)` (`recSlab_duh`, `Y` the previous level, `g` the insertions). Cut at the
window `T`: the propagated part and the insertion window go through the zero-time readings
(`sel_far_ins`), the newest rise through `window_selected`. So (`sel_level`)
`|nε⟨h,𝖯Z(r)⟩|≤|nε|2C(d+3,2)P‖h‖(A·brk(nT)+P∫‖g‖)+|b_0|Tn·(d+1)2C(d+3,2)[K₂Φ₁³Xd(h)+(K₁Φ₂+P√P³)‖h‖A'·brk(n,0)]`.
-/

namespace SlabHeat3D
open Matrix Finset Function FiniteMin Tensor
open scoped BigOperators Matrix InnerProductSpace
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {ν : ℝ}

set_option maxHeartbeats 1000000 in
/-- **The selected drift of a rise level.** -/
theorem sel_level (hν : 0<ν) :
    ∃ K1 K2 κ1 μ1 κ2 μ2 : ℝ,0 ≤ K1 ∧ 0 ≤ K2 ∧ 0 ≤ κ1 ∧ 0<μ1 ∧ 0 ≤ κ2 ∧ 0<μ2 ∧
      ∀ (n M : ℕ) [NeZero M] {ε : ℝ} (hε : 0≤ε) (hs : 3*ε<ν^4),0<n →
      ∀ {d : ℕ} (Y g : ℝ → Ten (SlabCoord (Site n M)) (d+3)) {Yp : ℝ → Ten (SlabCoord (Site n M)) (d+1)},
      Continuous Yp → (∀ u,SlotSymmetric (Yp u).ofLp) → Continuous g →
      (∀ u,Y u=((n:ℝ)*ε) • riseL (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹ d (Yp u)+g u) →
      ∀ {s0 r T Th A T0 A' X : ℝ},0 ≤ s0 → 0 ≤ T → (n:ℝ)*T ≤ Th → (n:ℝ)*T ≤ T0 → 0 ≤ A' → 0 ≤ X →
      TwoRd hν hε hs (duh (levGen hν hε hs (d+3) n s0) Y (r-T)) Th A →
      (∀ u ∈ Set.Ioc (r-T) r,TwoRd hν hε hs (Yp u) T0 A') → (∀ u ∈ Set.Ioc (r-T) r,‖Yp u‖ ≤ X) →
      ∀ h : Ten (SlabCoord (Site n M)) (d+3),
      |(n:ℝ)*ε*⟪h, selR (hartreeEnergyRoot n M hν zero_le_one hε hs) (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹
          (duh (levGen hν hε hs (d+3) n s0) Y r)⟫_ℝ| ≤
        |(n:ℝ)*ε| *((2*((d+2+1).choose 2:ℕ))*(physRowConst ν*‖h‖*(A*brk n (n*T)+physRowConst ν*∫ u in (r-T)..r,‖g u‖)))+
        |(n:ℝ)*ε^2| *(T*n)*(((d:ℝ)+1)*(2*((d+3).choose 2:ℕ))*
          (K2*phiF κ1 μ1 (n*T)^3*X*dRead (hartreeEnergyRoot n M hν zero_le_one hε hs) h+
            (K1*phiF κ2 μ2 (n*T)+physRowConst ν*Real.sqrt (physRowConst ν^3))*‖h‖*(A'*brk n 0))) := by
  obtain ⟨K1,K2,κ1,μ1,κ2,μ2,hK1,hK2,hκ1,hμ1,hκ2,hμ2,hw⟩ := window_selected hν
  refine ⟨K1,K2,κ1,μ1,κ2,μ2,hK1,hK2,hκ1,hμ1,hκ2,hμ2,
    fun n M _ ε hε hs hn d Y g Yp cYp sYp cg eY s0 r T Th A T0 A' X hs0 hT hTh hT0 hA' hX0 htw hRd hX h => ?_⟩
  set U := hartreeEnergyRoot n M hν zero_le_one hε hs
  set f : ℝ → Ten (SlabCoord (Site n M)) (d+3) := fun u => ((n:ℝ)*ε) • riseL U⁻¹ d (Yp u)
  have cf : Continuous f := ((riseL U⁻¹ d).continuous.comp cYp).const_smul _
  have eY' : Y=fun u => f u+g u := funext eY
  rw [eY'] at htw ⊢
  have h1 := sel_far_ins hν hε hs hn (j:=d+2) hs0 cf cg hT hTh htw h
  have h2 := hw n M hε hs hn Yp cYp sYp hT hT0 hA' hs0 hX0 hRd hX h
  rw [sel_re] at h2
  set W := ∫ u in (r-T)..r,NormedSpace.exp ((r-u) • levGen hν hε hs (d+3) n s0) (f u)
  have eW : W=∫ u in (r-T)..r,NormedSpace.exp ((r-u) • ((n:ℝ) •
      cSum (j:=d+3) (energyDriftMatrix U)ᵀ-s0 • 1)) (((n:ℝ)*ε) • riseL U⁻¹ d (Yp u)) := rfl
  rw [← eW] at h2
  set P1 := ⟪h, selR U U⁻¹ (duh (levGen hν hε hs (d+3) n s0) (fun u => f u+g u) r)⟫_ℝ
  set P2 := ⟪h, selR U U⁻¹ W⟫_ℝ
  have : (n:ℝ)*ε*P1=(n:ℝ)*ε*(P1-P2)+(n:ℝ)*ε*P2 := by ring
  rw [this]
  refine (abs_add_le _ _).trans (add_le_add ?_ h2)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)

end

end SlabHeat3D
