import SlabHeat3D.ParityTime
namespace SlabHeat3D
open MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal Matrix SchwartzMap InnerProductSpace ComplexConjugate Interval ContDiff
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1200000
local notation "μ" => cellLaw.prod waveLaw
local notation "H" => Lp ℂ 2 (cellLaw.prod waveLaw)
local notation "K" => Lp ℂ 2 waveLaw
variable {ν ℓ : ℝ}

/-- R12 (106)–(107) after the projection specified in R13 §1.
The derivative is only asserted on each fixed slab. -/
theorem parity_response {n M : ℕ} [NeZero M] {U : Matrix (Site n M) (Site n M) ℝ}
    {e : ℝ} {u : Fin (n+1) → ℂ} {h v : ℝ → H}
    (a : IsSlabResponse U ν e ℓ u h v) :
    let y := slabParity.orthogonalProjection ∘ h
    let z := slabParity.orthogonalProjection ∘ v
    y 0=0 ∧ ContinuousOn y (Ici 0) ∧ Continuous z ∧
      (∀ b,0≤b → HasDerivWithinAt y (z b) (Ici 0) b) ∧
      (∀ b c : ℝ,0≤b → 0≤c → ‖y c-y b‖≤responseCost ν ℓ*Real.sqrt |c-b|) ∧
      (∀ b : ℝ,0≤b → ∀ f : slabParity,responsePair f (y b)=
        responseAtTest ν e ℓ (fourthWick U (responseMatrix u f)) b) ∧
      (∀ b : ℝ,∀ f : slabParity,responsePair f (z b)=
        responseRate ν e ℓ (fourthWick U (responseMatrix u f)) b) := by
  obtain ⟨o,c,d,g,r,t,w⟩ := a
  let P := slabParity.orthogonalProjection
  refine ⟨show P (h 0)=0 by rw [o,map_zero],P.continuous.comp_continuousOn c,
    P.continuous.comp d,?_,?_,?_,?_⟩
  · intro b hb
    exact (P.restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt b (g b hb)
  · intro b q hb hq
    change ‖P (h q)-P (h b)‖≤_
    rw [←map_sub]
    exact (slabParity.norm_orthogonalProjection_apply_le _).trans (r b q hb hq)
  · intro b hb f
    exact (slab_projection_pair f.property _).trans (t b hb f)
  · intro b f
    exact (slab_projection_pair f.property _).trans (w b f)

end
end SlabHeat3D
