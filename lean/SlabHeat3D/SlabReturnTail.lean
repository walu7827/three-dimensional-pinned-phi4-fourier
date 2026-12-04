import SlabHeat3D.SlabPositionDecay
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open Set

/-- Uniform tail on any subinterval of the crossing window. The two
quadratic coefficient matrices may vary with both slab sizes. -/
theorem slab_return_tail {ν B A : ℝ} (hν : 0<ν) (hb : 0≤B) (ha : 0≤A) :
    ∃ E C : ℝ, 0<E ∧ 3*E<ν^4 ∧ 0<C ∧
    ∀ (n M : ℕ) [NeZero M], (n:ℝ)≤A*M →
    ∀ (ε : ℝ) (hε : 0≤ε) (_ : ε≤E) (hs : 3*ε<ν^4),
      let U := hartreeEnergyRoot n M hν (by norm_num : (0:ℝ)≤1) hε hs
      ∀ (X Y : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ)
        (T b : ℝ), 0≤T → T≤b → b≤B*n →
        |∫ t in T..b, fourthTensorPair (energyR2 U⁻¹ X) (fourthHarmonicFlow U t (energyR2 U⁻¹ Y))|≤
          C*(quadraticTensorNorm X*quadraticTensorNorm Y)*(1+T)^(-((1:ℝ)/6)) := by
  obtain ⟨E,K,p,k,q,h⟩ := slab_position_decay hν hb ha
  refine ⟨E,288/ν^4*K,p,k,by positivity,?_⟩
  intro n M inst aspect ε hε he hs U X Y T b ht le endpt
  have a := physical_fourth_tail_of_position_decay hν (by norm_num : (0:ℝ)≤1) hε hs X Y ht le q.le
    (fun t mem => h n M aspect ε hε he hs t (ht.trans mem.1) (mem.2.trans endpt))
  exact a.trans_eq (by ring)

/-- Uniform bound on the original signed [0,n] fourth return pairing. -/
theorem slab_return_bound {ν A : ℝ} (hν : 0<ν) (ha : 0≤A) :
    ∃ E C : ℝ, 0<E ∧ 3*E<ν^4 ∧ 0<C ∧
    ∀ (n M : ℕ) [NeZero M], (n:ℝ)≤A*M →
    ∀ (ε : ℝ) (hε : 0≤ε) (_ : ε≤E) (hs : 3*ε<ν^4),
      ∀ X Y : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ, (∀ i j, X i j=X j i) →
        |quadraticTensorPair X (physicalFourthReturn hν (by norm_num : (0:ℝ)≤1) hε hs Y)|≤
          C*(quadraticTensorNorm X*quadraticTensorNorm Y) := by
  obtain ⟨E,C,p,k,q,h⟩ := slab_return_tail hν zero_le_one ha
  refine ⟨E,C,p,k,q,?_⟩
  intro n M inst aspect ε hε he hs X Y symm
  rw [physical_fourth_return_pairing _ _ _ _ _ _ symm]
  simpa only [add_zero,Real.one_rpow,mul_one] using
    h n M aspect ε hε he hs X Y 0 n le_rfl (Nat.cast_nonneg _) (by simp)

end
end SlabHeat3D
