import SlabHeat3D.Balance224Physical
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology NNReal ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192
open scoped ContDiff
open PacketTopology Fin.CommRing
open scoped Real SchwartzMap FourierTransform ComplexConjugate

/-- The first K+1 degrees use a single tolerance. Beyond K the
specified damping already dominates the degree. -/
theorem choice225 (l K : ℕ) {ℓ a : ℝ} (lp : 0<ℓ) (ap : 0<a) :
    ∃ δ : ℝ,0<δ ∧ δ≤1/((K:ℝ)+1)^2 ∧
      ∀ i,ℓ*δ*((2*(l+i)+4:ℕ):ℝ)≤(a+damping214 l K i)/2 := by
  let J := fun i : ℕ => ((2*(l+i)+4:ℕ):ℝ)
  have jp (i) : 0<J i := by unfold J; positivity
  let δ := min (1/((K:ℝ)+1)^2) (min (1/(2*ℓ)) (a/(2*ℓ*J K)))
  have d : 0<δ := by have := jp K; unfold δ; positivity
  have h : δ≤1/(2*ℓ) ∧ δ≤a/(2*ℓ*J K) :=
    le_min_iff.mp (min_le_right _ _)
  refine ⟨δ,d,min_le_left ..,fun i => ?_⟩
  by_cases u : i≤K
  · have b := (le_div_iff₀ (mul_pos (by positivity : 0<2*ℓ) (jp K))).mp h.2
    have e : J i≤J K := by unfold J; exact_mod_cast (by omega : 2*(l+i)+4≤2*(l+K)+4)
    change ℓ*δ*J i≤_
    linarith only [b,mul_le_mul_of_nonneg_left e (mul_pos lp d).le,damping_pos215 l K i]
  · have b := (le_div_iff₀ (by positivity : 0<2*ℓ)).mp h.1
    have e : J i≤damping214 l K i := by
      rw [damping214,if_neg u]
      exact le_mul_of_one_le_right (jp i).le (Real.one_le_exp_iff.mpr (by positivity))
    change ℓ*δ*J i≤_
    linarith only [ap,e,mul_le_mul_of_nonneg_right b (jp i).le]

end
end SlabHeat3D.EulerSum
