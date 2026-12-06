import SlabHeat3D.Inner148Odd
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192

/-- R17 §2 uses (121) at fixed frequency and (120) for domination.
The fourth row may depend on frequency and on the board. -/
theorem innerHarmonic148 (ν K L A : ℝ) (hν : 0<ν) (k : 0≤K) (hl : 0≤L) (ha : 0≤A) :
    ∃ E C : ℝ,0<E ∧ 3*E<ν^4 ∧ 0≤C ∧
    ∀ (n M : ℕ) [NeZero M] (ε ξ : ℝ) (he : 0≤ε) (_ : ε≤E) (hs : 3*ε<ν^4)
      (Y : Site n M → SlabCoord (Site n M) → ℂ), 0<n → (n:ℝ)≤A*M → ReturnFrame Y K →
      (∀ l b,Y (mirrorSite l) (packetMirror b)= -Y l b) →
      let W := hartreeEnergyRoot n M hν zero_le_one he hs
      let z := sourceRead ν 1 ε (L*n) ξ (energyAppellTensor W (referenceGibbs W) (triple148 W Y))
      ‖z‖≤C ∧ ∀ R,1≤R → R≤L*n → ‖z‖≤C*rate42 n ε ξ R := by
  let a : Unit → DiagramShape := fun _ => ⟨1,Unit,Empty⟩
  let b := fun i => (a i).withThree
  let D₀ := max 1 (K*forwardCost ν 1)
  obtain ⟨D,h⟩ := r14_120 b ν D₀ hν
  obtain ⟨E,F,ep,es,fp,f⟩ := r14_121_positions a ν D₀ L A hν hl ha
  refine ⟨E,max (Real.sqrt L*D) F,ep,es,fp.trans (le_max_right _ _),?_⟩
  intro n M _ ε ξ he small hs Y hn size bd odd W z
  let X : ∀ i,(b i).Input n M := fun _ => innerGraph148 (physicalRow148 W Y)
  have eqn : diagramSum b X W=(innerGraph148 (physicalRow148 W Y)).test W := by
    funext x
    change (∑ _ : Unit,(innerGraph148 (physicalRow148 W Y)).test W x)=_
    rw [Fintype.sum_unique]
  have o : ∀ x,diagramSum b X W (slabReflection x)= -diagramSum b X W x :=
    eqn.symm ▸ innerGraph148_odd hν he hs odd
  have ok : ∀ i,(X i).admissible := fun _ => innerGraph148_ok _
  have bound : ∀ i,(X i).Bounded D₀ := fun _ => innerGraph148_bound hν he hs k bd
  unfold z
  rw [←innerGraph148_test hν he hs,←eqn]
  constructor
  · obtain ⟨m,_,p,_⟩ := h n M ε 0 0 he hs X le_rfl le_rfl ok bound o
    rw [diagram_at_zero hν he hs b X] at m p
    have g := source_read_bound hν zero_le_one he hn ξ (by positivity : 0≤L*n) m
    exact g.trans ((mul_le_mul (short_window_rate (ξ:=ξ) n hl he).1
      ((le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans p)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans (le_max_left _ _))
  · intro R hr rt
    exact (f n M ε ξ R he small hs X hn size hr rt
      (fun _ => ⟨(),innerGraph148_legs _⟩) ok bound o).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (rate42_nonneg n he hr))

end
end SlabHeat3D.EulerSum
