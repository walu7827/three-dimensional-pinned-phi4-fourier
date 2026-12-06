import SlabHeat3D.PropagatedForce
import SlabHeat3D.ExpandedPower
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory
open scoped Matrix ComplexConjugate
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
universe u v w z

variable {ι : Type*} [Fintype ι] (a : ι → DiagramShape) (ν L : ℝ)

theorem force_power_bound :
    ∃ C : ℝ,∀ p : ForceInput ν L a,
      MemLp (ForceInput.forced a p) 2 p.board.law ∧
      testPower ν 1 p.board.ε (ForceInput.forced a p)≤C := by
  have odd (p : ForceInput ν L a) (x) :
      ForceInput.forced a p (slabReflection x)= -ForceInput.forced a p x :=
    sum_force_odd p.board.pos p.board.nonneg p.board.small a p.X p.ht p.odd x
  obtain ⟨C,h⟩ := (propagated_force_expanded a ν L).power (fun p x => by rw [odd])
  refine ⟨C,fun p => ?_⟩
  obtain ⟨m,b⟩ := h p
  change MemLp (-(ForceInput.forced a p)) 2 p.board.law at m
  exact ⟨by simpa using m.neg,by simpa only [testPower,norm_neg] using b⟩

/-- R14 (120), both inequalities with one constant chosen before the
board, coupling, propagation times and coefficients. A fixed sum can
mix degrees. Only the total input must be odd. The two-input covariance
comparison without parity is sum_two_time_bound. -/
theorem r14_120 (hν : 0<ν) :
    ∃ C : ℝ,∀ (n M : ℕ) [NeZero M] (ε t u : ℝ) (he : 0≤ε) (hs : 3*ε<ν^4)
      (X : ∀ i,(a i).Input n M),
      0≤t → 0≤u → (∀ i,(X i).admissible) → (∀ i,(X i).Bounded L) →
      let U := hartreeEnergyRoot n M hν zero_le_one he hs
      let G := gibbs n M ν 1 ε
      let H := referenceGibbs U
      let B := hartreePerturbation (hartreeProfile n M hν zero_le_one he hs)
      let Z := diagramSum a X U
      let F := harmonicTransition U t Z
      let Q := harmonicTransition U u Z
      (∀ x,Z (slabReflection x)= -Z x) →
      MemLp F 2 G ∧ MemLp (B F) 2 G ∧
      Real.sqrt (testPower ν 1 ε F)+Real.sqrt (testPower ν 1 ε (B F))≤C ∧
      ‖(centeredPair G F Q-centeredPair H F Q)/(slabVolume n M:ℂ)‖≤C*ε := by
  obtain ⟨K,h⟩ := force_power_bound a ν L
  let D := ∑ i,∑ j,differenceBound (a i) (a j) ν L
  let R := ∑ i,∑ j,covarianceBound (a i) (a j) ν L
  refine ⟨max (Real.sqrt R+Real.sqrt K) D,?_⟩
  intro n M _ ε t u he hs X ht hu ok bd U G H B Z F Q odd
  let p : Board ν := ⟨n,M,ε,hν,he,hs⟩
  let b : ForceInput ν L a := ⟨p,t,ht,X,ok,bd,odd⟩
  obtain ⟨f,r⟩ := sum_transition_power hν he hs a X ht ok bd odd
  obtain ⟨g,k⟩ := h b
  refine ⟨f,g,(add_le_add (Real.sqrt_le_sqrt r) (Real.sqrt_le_sqrt k)).trans
    (le_max_left _ _),?_⟩
  rw [mul_comm _ ε]
  exact (sum_two_time_bound hν he hs a X a X ht hu ok ok bd bd).2.trans
    (mul_le_mul_of_nonneg_left (le_max_right _ _) he)

end
end SlabHeat3D.EulerSum
