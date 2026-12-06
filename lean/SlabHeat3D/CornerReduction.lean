import SlabHeat3D.CornerKernel
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion

open Set

theorem OffCorners.remaining {a d : ℝ} {w : AngularPoint → ℂ} (h : OffCorners a d w)
    {m : ℝ} (hm : m ∈ Icc a d) {v z : RealTriple} (hz : z ∈ angleCube)
    (hw : ((m,v),z) ∈ tsupport w) :
    (∃ u, first m v z u≠0) ∨
    ∃ u e i j, second m z u i*second m z e j≠second m z u j*second m z e i := by
  by_contra! k
  exact h.away ((m,v),z) ⟨hm,hz,k.1,k.2⟩ hw

def RemainingDispersion (ν : ℝ) (w : AngularPoint → ℂ) : Prop :=
  ∀ R : ℝ, 0<R → ∃ η K : ℝ, 0<η ∧ η≤1 ∧ 0<K ∧
    ∀ m ∈ Icc (ν^2) (ν^2+η), ∀ t : ℝ, 1≤t → ∀ k : FrequencyTriple,
      boundedVelocity R t k → dispersionWeight t*‖weightedKernel w m t k‖≤K

theorem transfer_kernel {A B D : ℝ} {x y : ℂ} (ha : 0≤A)
    (h : A*‖x-y‖≤D) (b : A*‖y‖≤B) : A*‖x‖≤D+B := by
  apply (mul_le_mul_of_nonneg_left (norm_le_norm_sub_add x y) ha).trans
  rw [mul_add]
  exact add_le_add h b

/-- Exact reduction of the scalar input to the original position bound.
The surviving kernel retains the original averaging convention, integer
frequencies, velocity cutoff and one-sided mass quantifiers. -/
theorem scalar_without_corners {ν : ℝ} (hν : 0<ν) :
    ∃ w K, OffCorners (ν^2) (ν^2+1) w ∧ 0<K ∧
      (∀ m t : ℝ, 1≤t → ∀ k, dispersionWeight t*
        ‖scalarKernel m (-1) t k-weightedKernel w m t k‖≤K) ∧
      (LocalScalarDispersion ν ↔ RemainingDispersion ν w) := by
  obtain ⟨w,D,h,p,b⟩ := remove_corners (d := ν^2+1) (by positivity : 0<ν^2)
  refine ⟨w,D,h,p,b,?_,?_⟩
  · intro full R hr
    obtain ⟨η,K,he,hk,f⟩ := full R hr
    refine ⟨min η 1,D+K,lt_min he one_pos,min_le_right _ _,add_pos p hk,?_⟩
    intro m hm t ht k hv
    have a := b m t ht k
    rw [norm_sub_rev] at a
    exact transfer_kernel (dispersion_weight_pos (zero_le_one.trans ht)).le a
      (f m ⟨hm.1,hm.2.trans (add_le_add le_rfl (min_le_left _ _))⟩ t ht k hv)
  · intro rest R hr
    obtain ⟨η,K,he,_,hk,f⟩ := rest R hr
    refine ⟨η,D+K,he,add_pos p hk,?_⟩
    intro m hm t ht k hv
    exact transfer_kernel (dispersion_weight_pos (zero_le_one.trans ht)).le
      (b m t ht k) (f m hm t ht k hv)

end Dispersion

end
end SlabHeat3D
