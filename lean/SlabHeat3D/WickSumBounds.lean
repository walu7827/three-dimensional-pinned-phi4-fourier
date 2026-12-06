import SlabHeat3D.WickSumTransition
import SlabHeat3D.FiniteWickCentering
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory
open scoped Matrix ComplexConjugate
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Ph" => Phase n M

variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one he hs
local notation "H" => referenceGibbs U
local notation "G" => gibbs n M ν 1 ε

variable {ι : Type*} [Fintype ι] (a : ι → DiagramShape)
  (X : ∀ i,(a i).Input n M)

variable {κ : Type*} [Fintype κ] (b : κ → DiagramShape) (Y : ∀ j,(b j).Input n M)
    {L t u : ℝ}
local notation "Z" => harmonicTransition U t (diagramSum a X U)
local notation "Q" => harmonicTransition U u (diagramSum b Y U)
local notation "V₀" => (slabVolume n M:ℂ)

theorem sum_centering (ht : 0≤t) (hu : 0≤u) (μ : Measure Ph) (law : μ=G ∨ μ=H) :
    Integrable Z μ ∧ Integrable (fun x => conj (Z x)*Q x) μ ∧
    centeredPair μ Z Q=∑ i,∑ j,centeredPair μ
      (harmonicTransition U t ((X i).test U)) (harmonicTransition U u ((Y j).test U)) := by
  have f (i) := (two_time_integrable (a i) (a i) hν he hs (X i) (X i) ht ht μ law).1
  have g (j) := (two_time_integrable (b j) (b j) hν he hs (Y j) (Y j) hu hu μ law).1
  rw [sum_transition hν he hs a X ht,sum_transition hν he hs b Y hu]
  exact ⟨integrable_finset_sum _ (fun i _ => f i),finite_centered_pair μ _ _ f g
    (fun i j => (two_time_integrable (a i) (b j) hν he hs (X i) (Y j) ht hu μ law).2.2)⟩

/-- R14 (120), including cross terms between unrelated diagrams and
different degrees. All means are kept until after the two finite sums. -/
theorem sum_two_time_bound (ht : 0≤t) (hu : 0≤u)
    (hx : ∀ i,(X i).admissible) (hy : ∀ j,(Y j).admissible)
    (x : ∀ i,(X i).Bounded L) (y : ∀ j,(Y j).Bounded L) :
    ‖centeredPair G Z Q/V₀‖≤∑ i,∑ j,covarianceBound (a i) (b j) ν L ∧
    ‖(centeredPair G Z Q-centeredPair H Z Q)/V₀‖≤
      ε*(∑ i,∑ j,differenceBound (a i) (b j) ν L) := by
  have h (i j) := two_time_wick (a i) (b j) hν he hs (X i) (Y j) ht hu
    (hx i) (hy j) (x i) (y j)
  rw [(sum_centering hν he hs a X b Y ht hu G (.inl rfl)).2.2,
    (sum_centering hν he hs a X b Y ht hu H (.inr rfl)).2.2]
  simp only [←sum_sub_distrib,sum_div,mul_sum]
  exact ⟨(norm_sum_le _ _).trans (sum_le_sum fun i _ =>
      (norm_sum_le _ _).trans (sum_le_sum fun j _ => (h i j).1)),
    (norm_sum_le _ _).trans (sum_le_sum fun i _ =>
      (norm_sum_le _ _).trans (sum_le_sum fun j _ => (h i j).2))⟩

/-- The unforced norm in the first inequality of (120). testPower
is the squared original norm, including its single volume divisor. -/
theorem sum_transition_power (ht : 0≤t) (hx : ∀ i,(X i).admissible)
    (x : ∀ i,(X i).Bounded L)
    (odd : ∀ z,diagramSum a X U (slabReflection z)= -diagramSum a X U z) :
    MemLp Z 2 G ∧ testPower ν 1 ε Z≤∑ i,∑ j,covarianceBound (a i) (a j) ν L := by
  obtain ⟨i,j,_⟩ := sum_centering hν he hs a X a X ht ht G (.inl rfl)
  obtain ⟨m,e⟩ := reflected_power i j (sum_transition_odd hν he hs a X ht odd)
  exact ⟨m,e.trans_le (sum_two_time_bound hν he hs a X a X ht ht hx hx x x).1⟩

end
end SlabHeat3D.EulerSum
