import SlabHeat3D.SlabReturnTail
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open Set
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M

/-- Round 3, the Hilbert-Schmidt norm of the entrywise square divided
by the square root of the entire slab volume. -/
def slabBubble (U : Matrix I I ℝ) (t : ℝ) :=
  Real.sqrt ((∑ i : I, ∑ j : I, positionReading U U⁻¹ t i j ^ 4)/(Fintype.card I:ℝ))

theorem bubble_continuous (U : Matrix I I ℝ) : Continuous (slabBubble U) := by
  have h (i j : I) : Continuous (fun t => positionReading U U⁻¹ t i j) := by
    have c : Continuous (fun t => oneCoefficientFlow U t (energyPositionRow U⁻¹ j)) :=
      continuous_iff_continuousAt.mpr (fun t => (one_coefficient_flow_derivative U _ t).continuousAt)
    unfold positionReading dotProduct
    fun_prop
  unfold slabBubble
  fun_prop

theorem bubble_native {ν ε : ℝ} (hν : 0<ν) (hε : 0≤ε) (hs : 3*ε<ν^4) (t : ℝ) :
    let U := hartreeEnergyRoot n M hν (by norm_num : (0:ℝ)≤1) hε hs
    let H := physicalHartree n M hν (by norm_num : (0:ℝ)≤1) hε hs
    slabBubble U t=Real.sqrt ((∑ i : I, ∑ j : I, ((hartreeState U U⁻¹ t (H⁻¹.col i,0)).1 j)^4)/
      (((n:ℝ)+1)*(M:ℝ)^2)) := by
  intro U H
  have card : (Fintype.card I:ℝ)=((n:ℝ)+1)*(M:ℝ)^2 := by
    simp [Site,Fintype.card_prod,pow_two]
  unfold slabBubble U H
  simp only [card,physical_native_position_covariance]

theorem bubble_le_maximum {ν ε : ℝ} (hν : 0<ν) (hε : 0≤ε) (hs : 3*ε<ν^4)
    {t : ℝ} (ht : 0≤t) :
    let U := hartreeEnergyRoot n M hν (by norm_num : (0:ℝ)≤1) hε hs
    slabBubble U t≤positionMaximum U U⁻¹ t*(1/ν^2) := by
  intro U
  let L := positionMaximum U U⁻¹ t
  have p : 0≤L := position_maximum_nonneg _ _ _
  have row (i : I) : (∑ j : I, positionReading U U⁻¹ t i j ^ 4)≤(L*(1/ν^2))^2 := by
    rw [mul_pow]
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (physical_position_row_column hν (by norm_num : (0:ℝ)≤1) hε hs ht i).1 (sq_nonneg L))
    unfold legMass
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    have h : positionReading U U⁻¹ t i j ^ 2≤L^2 := by
      rw [←sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (position_reading_le_maximum _ _ _ _ _) _
    rw [show (4:ℕ)=2+2 by rfl,pow_add]
    exact mul_le_mul_of_nonneg_right h (sq_nonneg _)
  have v : 0<(Fintype.card I:ℝ) := by positivity
  apply Real.sqrt_le_iff.mpr
  refine ⟨mul_nonneg p (by positivity),(div_le_iff₀ v).mpr ?_⟩
  apply (Finset.sum_le_sum (fun i _ => row i)).trans
  rw [sum_const,card_univ,nsmul_eq_mul,mul_comm]

theorem slab_bubble_decay {ν B A : ℝ} (hν : 0<ν) (hb : 0≤B) (ha : 0≤A) :
    ∃ E C : ℝ, 0<E ∧ 3*E<ν^4 ∧ 0<C ∧
    ∀ (n M : ℕ) [NeZero M], (n:ℝ)≤A*M →
    ∀ (ε : ℝ) (hε : 0≤ε) (_ : ε≤E) (hs : 3*ε<ν^4) (t : ℝ), 0≤t → t≤B*n →
      let U := hartreeEnergyRoot n M hν (by norm_num : (0:ℝ)≤1) hε hs
      slabBubble U t≤C*(1+t)^(-((7:ℝ)/6)) := by
  obtain ⟨E,K,p,k,q,h⟩ := slab_position_decay hν hb ha
  refine ⟨E,K*(1/ν^2),p,k,by positivity,?_⟩
  intro n M inst aspect ε hε he hs t ht le U
  apply (bubble_le_maximum hν hε hs ht).trans
  exact (mul_le_mul_of_nonneg_right (h n M aspect ε hε he hs t ht le)
    (by positivity : 0≤1/ν^2)).trans_eq (mul_right_comm _ _ _)

end
end SlabHeat3D
