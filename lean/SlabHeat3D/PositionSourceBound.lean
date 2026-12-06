import SlabHeat3D.ThreePositionMean
import SlabHeat3D.MeanFiniteSum
import SlabHeat3D.SlabPositionDecay
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter
open scoped Matrix ComplexConjugate Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {n M k : ℕ} [NeZero M]
local notation "TG" => Function.HasTemperateGrowth
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one he hs
local notation "H" => referenceGibbs U


/-- The shape parameter records just the remaining degree. The graph
itself has the three distinguished slots first, as in R14 §2. -/
def DiagramShape.withThree (a : DiagramShape) : DiagramShape :=
  { a with degree := a.degree+3 }

variable {ι : Type*} [Fintype ι] (a : ι → DiagramShape)

def sumPositionCost (ν L D : ℝ) :=
  (Fintype.card ι:ℝ)*∑ i,positionCost (a i).Vertex (a i).Edge (a i).degree ν L D

theorem position_sum_power {D L R : ℝ} (hR : 0<R) (hd : 0≤D)
    (decay : ∀ t ∈ Icc (0:ℝ) R,positionMaximum U U⁻¹ t≤D*(1+t)^(-((7:ℝ)/6)))
    (X : ∀ i,(a i).withThree.Input n M)
    (legs : ∀ i,∃ v,(X i).threePositions v)
    (ok : ∀ i,(X i).admissible) (bd : ∀ i,(X i).Bounded L) :
    slabPower H (harmonicMean U R (diagramSum (fun i => (a i).withThree) X U))≤
      sumPositionCost a ν L D/R := by
  have g (i) : TG (harmonicMean U R ((X i).test U)) := by
    rw [diagram_inverse_chart hν he hs,harmonic_tensor_mean hν he hs hR]
    exact energy_tensor_growth _ _ _
  rw [mean_diagram_sum hν he hs _ X hR.le,sumPositionCost,mul_div_assoc,sum_div]
  apply (finite_mean_power hν he hs _ g).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine sum_le_sum fun i _ => ?_
  obtain ⟨v,h⟩ := legs i
  exact three_position_mean hν he hs (X i) v hR hd decay h (ok i) (bd i)

/-- R14 (121) for the three unshifted position legs used in (122).
Only the whole finite sum must be odd. The threshold and constant are
chosen before both sizes, the frequency, averaging time and diagrams. -/
theorem r14_121_positions (ν L β A : ℝ) (hν : 0<ν) (hb : 0≤β) (ha : 0≤A) :
    ∃ E K : ℝ,0<E ∧ 3*E<ν^4 ∧ 0≤K ∧
    ∀ (n M : ℕ) [NeZero M] (ε ξ R : ℝ) (he : 0≤ε) (_ : ε≤E) (hs : 3*ε<ν^4)
      (X : ∀ i,(a i).withThree.Input n M),
      0<n → (n:ℝ)≤A*M → 1≤R → R≤β*n →
      (∀ i,∃ v,(X i).threePositions v) →
      (∀ i,(X i).admissible) → (∀ i,(X i).Bounded L) →
      let W := hartreeEnergyRoot n M hν zero_le_one he hs
      let Z := diagramSum (fun i => (a i).withThree) X W
      (∀ x,Z (slabReflection x)= -Z x) →
      ‖sourceRead ν 1 ε (β*n) ξ Z‖≤K*((Real.sqrt R)⁻¹+
        Real.sqrt ε+R*(ε+Real.sqrt (1/((n:ℝ)+1))+|ξ|)) := by
  obtain ⟨E,D,ep,es,dp,d⟩ := slab_position_decay hν hb ha
  obtain ⟨C,cp,c⟩ := r14_short_reduction (fun i => (a i).withThree) ν L β hν hb
  let F := max (sumPositionCost a ν L D) 0
  let b := Real.sqrt F
  have fp : 0≤F := le_max_right _ _
  have bp : 0≤b := Real.sqrt_nonneg _
  refine ⟨E,C*(1+b),ep,es,by positivity,?_⟩
  intro n M _ ε ξ R he small hs X hn size hr rt legs ok bd W Z odd
  have rp : 0<R := zero_lt_one.trans_le hr
  have pow := position_sum_power hν he hs a rp dp.le
    (fun t ht => d n M size ε he small hs t ht.1 (ht.2.trans rt)) X legs ok bd
  have s := Real.sqrt_le_sqrt (pow.trans (div_le_div_of_nonneg_right
    (show sumPositionCost a ν L D≤F from le_max_left _ _) rp.le))
  rw [Real.sqrt_div fp,div_eq_mul_inv] at s
  apply (c n M ε ξ R he hs X hn hr rt ok bd odd).trans
  rw [mul_assoc C]
  apply mul_le_mul_of_nonneg_left _ cp
  have t : 0≤Real.sqrt ε+R*(ε+Real.sqrt (1/((n:ℝ)+1))+|ξ|) := by positivity
  change Real.sqrt (slabPower (referenceGibbs W) (harmonicMean W R Z))≤b*(Real.sqrt R)⁻¹ at s
  linarith only [s,mul_nonneg bp t,show 0≤(Real.sqrt R)⁻¹ by positivity]

end
end SlabHeat3D.EulerSum
