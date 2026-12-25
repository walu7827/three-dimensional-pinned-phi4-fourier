import SlabHeat3D.M4SelE
import SlabHeat3D.M4RiseSharp
import SlabHeat3D.M4NewestGen
import SlabHeat3D.M4TrialSlab

/-!
# M4: the summed levels in Duhamel form

growing.tex, proof of le:gr-identities: the summed level `Z_{i+1}=∑_{l≤P}Z_{i+1,l}` solves
`Z_{i+1}=duh(n𝖢-s_{i+1},nε𝖱Z_i+b_0𝒫(Z_{i+1}-Z_{i+1,P}))` (`slabSum_duh`, from `sumZ_duh`). It is
the form in which `sel_level` reads the selected drift of the test grade of level `i+1`.
-/

namespace SlabHeat3D
open Finset Function Tensor FiniteMin Matrix
open scoped InnerProductSpace
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
variable {ν ε : ℝ} (hν : 0<ν) (hε : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one hε hs

/-- **The summed levels in Duhamel form.** -/
theorem slabSum_duh (b0 H : ℝ) (sc : ℕ → ℝ) {ι : Type*} [Fintype ι] (a τ : ι → ℝ) (z : ι → ℤ × ℤ)
    {χ : ℝ → ℝ} (hχ : Continuous χ) (S0 : Ten J 4) (P i : ℕ) (r : ℝ) :
    slabSum hν hε hs b0 H sc a τ z χ S0 P (i+1) r=
      duh (levGen hν hε hs (2*i+3+3) n (sc (i+1)))
        (fun u => ((n:ℝ)*ε) • riseL (U)⁻¹ (2*i+3) (slabSum hν hε hs b0 H sc a τ z χ S0 P i u)+
          b0 • grP (U) H a τ z (2*(i+1)+4) (slabSum hν hε hs b0 H sc a τ z χ S0 P (i+1) u-
            recSlab (U) (U)⁻¹ ε b0 H sc a τ z χ S0 (i+1) P u)) r :=
  sumZ_duh (E:=fun i => Ten J (2*i+4))
    (fun i => (n:ℝ) • cSum (energyDriftMatrix (U))ᵀ-sc i • 1) (fun i => grP (U) H a τ z (2*i+4))
    (fun i => ((n:ℝ)*ε) • riseL (U)⁻¹ (2*i+3)) b0 P (src:=fun r => χ r • S0)
    (hχ.smul (continuous_const (y:=S0))) i r

end

variable {ν : ℝ}

set_option maxHeartbeats 1000000 in
/-- **The selected drift of a summed level** (`sel_level` on `slabSum_duh`): the newest rise
is read from the previous summed level, the insertions `b_0𝒫(Z_{i+1}-Z_{i+1,P})` by their norm. -/
theorem sel_sum_level (hν : 0<ν) :
    ∃ K1 K2 κ1 μ1 κ2 μ2 : ℝ,0 ≤ K1 ∧ 0 ≤ K2 ∧ 0 ≤ κ1 ∧ 0<μ1 ∧ 0 ≤ κ2 ∧ 0<μ2 ∧
      ∀ (n M : ℕ) [NeZero M] {ε : ℝ} (hε : 0≤ε) (hs : 3*ε<ν^4),0<n →
      ∀ (b0 H : ℝ) (sc : ℕ → ℝ) {ι : Type*} [Fintype ι] (a τ : ι → ℝ) (z : ι → ℤ × ℤ)
        {χ : ℝ → ℝ} (hχ : Continuous χ) (S0 : Ten (SlabCoord (Site n M)) 4) (hS : ∀ p,permL p S0=S0) (P i : ℕ)
      {r T Th A T0 A' X : ℝ},0 ≤ sc (i+1) → 0 ≤ T → (n:ℝ)*T ≤ Th → (n:ℝ)*T ≤ T0 → 0 ≤ A' → 0 ≤ X →
      TwoRd hν hε hs (slabSum hν hε hs b0 H sc a τ z χ S0 P (i+1) (r-T)) Th A →
      (∀ u ∈ Set.Ioc (r-T) r,TwoRd hν hε hs (slabSum hν hε hs b0 H sc a τ z χ S0 P i u) T0 A') →
      (∀ u ∈ Set.Ioc (r-T) r,‖slabSum hν hε hs b0 H sc a τ z χ S0 P i u‖ ≤ X) →
      ∀ h : Ten (SlabCoord (Site n M)) (2*i+3+3),
      |(n:ℝ)*ε*⟪h, selR (hartreeEnergyRoot n M hν zero_le_one hε hs) (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹
          (slabSum hν hε hs b0 H sc a τ z χ S0 P (i+1) r)⟫_ℝ| ≤
        |(n:ℝ)*ε| *((2*((2*i+3+2+1).choose 2:ℕ))*(physRowConst ν*‖h‖*(A*brk n (n*T)+physRowConst ν*
          ∫ u in (r-T)..r,‖b0 • grP (hartreeEnergyRoot n M hν zero_le_one hε hs) H a τ z (2*(i+1)+4)
            (slabSum hν hε hs b0 H sc a τ z χ S0 P (i+1) u-recSlab (hartreeEnergyRoot n M hν zero_le_one hε hs)
              (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹ ε b0 H sc a τ z χ S0 (i+1) P u)‖)))+
        |(n:ℝ)*ε^2| *(T*n)*((((2*i+3:ℕ):ℝ)+1)*(2*((2*i+3+3).choose 2:ℕ))*
          (K2*phiF κ1 μ1 (n*T)^3*X*dRead (hartreeEnergyRoot n M hν zero_le_one hε hs) h+
            (K1*phiF κ2 μ2 (n*T)+physRowConst ν*Real.sqrt (physRowConst ν^3))*‖h‖*(A'*brk n 0))) := by
  obtain ⟨K1,K2,κ1,μ1,κ2,μ2,hK1,hK2,hκ1,hμ1,hκ2,hμ2,hl⟩ := sel_level hν
  refine ⟨K1,K2,κ1,μ1,κ2,μ2,hK1,hK2,hκ1,hμ1,hκ2,hμ2,
    fun n M _ ε hε hs hn b0 H sc ι _ a τ z χ hχ S0 hS P i r T Th A T0 A' X hsc hT hTh hT0 hA' hX0 htw hRd hX h => ?_⟩
  set U := hartreeEnergyRoot n M hν zero_le_one hε hs
  set Zs := slabSum hν hε hs b0 H sc a τ z χ S0 P
  have cZ : ∀ k,Continuous (Zs k) := fun k => continuous_finset_sum _ fun l _ =>
    rec_slab_cont U U⁻¹ ε b0 H sc a τ z S0 hχ k l
  have cR : ∀ l,Continuous (recSlab U U⁻¹ ε b0 H sc a τ z χ S0 (i+1) l) := fun l =>
    rec_slab_cont U U⁻¹ ε b0 H sc a τ z S0 hχ (i+1) l
  have sZ : ∀ u,SlotSymmetric (Zs i u).ofLp := fun u => by
    refine sym_of_fixed fun p => ?_
    simp only [Zs,slabSum,map_sum]
    exact sum_congr rfl fun l _ => rec_slab_symm U U⁻¹ ε b0 H sc a τ z hχ S0 hS i l u p
  set g : ℝ → Ten (SlabCoord (Site n M)) (2*i+3+3) := fun u => b0 • grP U H a τ z (2*(i+1)+4)
    (Zs (i+1) u-recSlab U U⁻¹ ε b0 H sc a τ z χ S0 (i+1) P u)
  have cg : Continuous g := ((grP U H a τ z (2*(i+1)+4)).continuous.comp ((cZ (i+1)).sub (cR P))).const_smul b0
  set Y : ℝ → Ten (SlabCoord (Site n M)) (2*i+3+3) := fun u => ((n:ℝ)*ε) • riseL U⁻¹ (2*i+3) (Zs i u)+g u
  have eZ : ∀ r',Zs (i+1) r'=duh (levGen hν hε hs (2*i+3+3) n (sc (i+1))) Y r' := fun r' =>
    slabSum_duh hν hε hs b0 H sc a τ z hχ S0 P i r'
  rw [eZ] at htw ⊢
  exact hl n M hε hs hn Y g (cZ i) sZ cg (fun u => rfl) hsc hT hTh hT0 hA' hX0 htw hRd hX h

end SlabHeat3D
