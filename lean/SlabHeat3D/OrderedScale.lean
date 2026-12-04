import SlabHeat3D.RestrictedBound
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open Set
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "VType" => Matrix I I ℝ

theorem restricted_moments {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε) (hs : 3*ε<ν^4)
    {a b z L : ℝ} (ha : 0<a) (hab : a≤b) (hz : 0<z) (hl : 0≤L)
    {S : Set FiveTimes} (m : MeasurableSet S) (cut : b≤L*z ∨ S ⊆ lagSquare L) :
    let U := hartreeEnergyRoot n M hν hg hε hs
    ‖restrictedMiddle U ε S z a b‖≤(162/ν^4)*ε^4*((n:ℝ)+1)*
      bubbleMoment (slabBubble U) 0 L*bubbleMoment (slabBubble U) 1 L := by
  intro U
  apply (restricted_middle_bound (n := n) (M := M) hν hg hε hs ha hab hz hl m cut).2.trans
  apply (mul_le_mul_of_nonneg_left
    (bubble_triangle_bound hl (bubble_continuous U) (fun _ => Real.sqrt_nonneg _))
    (by positivity : 0≤162*ε^4*((n:ℝ)+1)/(4*ν^4))).trans_eq
  ring

theorem thickness_power {n ε D : ℝ} (hn : 1≤n) (hd : ε^2*n≤D) :
    ε^4*(n+1)*n^((5:ℝ)/6)≤2*D^2*n^(-((1:ℝ)/6)) := by
  have p : 0<n := by linarith
  have e : n^((5:ℝ)/6)=n*n^(-((1:ℝ)/6)) := by
    conv_rhs => lhs; rw [←Real.rpow_one n]
    rw [←Real.rpow_add p]
    norm_num
  have k := pow_le_pow_left₀ (by positivity : 0≤ε^2*n) hd 2
  have j := mul_le_mul_of_nonneg_left (by linarith : n+1≤2*n) (by positivity : 0≤ε^4*n)
  rw [e,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (by nlinarith only [k,j]) (by positivity)

/-- Both rates in Round 4 (27). The first constant does not depend on a
bound for kinetic thickness. Every measurable cut uses the same constant. -/
theorem restricted_scale {ν B A : ℝ} (hν : 0<ν) (hb : 0≤B) (ha : 0≤A) :
    ∃ E C : ℝ, 0<E ∧ 3*E<ν^4 ∧ 0<C ∧
    ∀ (n M : ℕ) [NeZero M], 1≤n → (n:ℝ)≤A*M →
    ∀ (ε : ℝ) (hε : 0≤ε) (_ : ε≤E) (hs : 3*ε<ν^4),
    ∀ a b z : ℝ, 0<a → a≤b → 0<z → b≤B*n*z →
    ∀ S : Set FiveTimes, MeasurableSet S →
      let U := hartreeEnergyRoot n M hν (by norm_num : (0:ℝ)≤1) hε hs
      ‖restrictedMiddle U ε S z a b‖≤C*(ε^4*((n:ℝ)+1)*(n:ℝ)^((5:ℝ)/6)) ∧
      ∀ D : ℝ, ε^2*n≤D →
        ‖restrictedMiddle U ε S z a b‖≤C*(2*D^2)*(n:ℝ)^(-((1:ℝ)/6)) := by
  obtain ⟨E,K,p,k,q,h⟩ := slab_bubble_moments hν hb ha
  let C := (162/ν^4)*(6*K)*(6/5*K)*(1+B)^((5:ℝ)/6)
  have cp : 0<C := by unfold C; positivity
  refine ⟨E,C,p,k,cp,?_⟩
  intro n M inst hn aspect ε hε he hs a b z i j t u S m U
  have np : 1≤(n:ℝ) := by exact_mod_cast hn
  have l : 0≤B*(n:ℝ) := by positivity
  obtain ⟨_,v,w,r⟩ := h n M aspect ε hε he hs (B*n) l le_rfl
  have first : ‖restrictedMiddle U ε S z a b‖≤C*(ε^4*((n:ℝ)+1)*(n:ℝ)^((5:ℝ)/6)) := by
    apply (restricted_moments (n := n) (M := M) hν (by norm_num : (0:ℝ)≤1)
      hε hs i j t l m (Or.inl u)).trans
    have s := Real.rpow_le_rpow (by linarith : 0≤1+B*n)
      (by linarith : 1+B*n≤(1+B)*n) (by norm_num : (0:ℝ)≤5/6)
    rw [Real.mul_rpow (by positivity) (by positivity : 0≤(n:ℝ))] at s
    have d := r.trans (mul_le_mul_of_nonneg_left s (by positivity : 0≤6/5*K))
    rw [mul_assoc _ (bubbleMoment _ 0 _)]
    apply (mul_le_mul_of_nonneg_left (mul_le_mul v d w (by positivity))
      (by positivity : 0≤162/ν^4*ε^4*((n:ℝ)+1))).trans_eq
    unfold C
    ring
  refine ⟨first,fun D hd => first.trans ?_⟩
  rw [mul_assoc C]
  exact mul_le_mul_of_nonneg_left (thickness_power np hd) cp.le


end
end SlabHeat3D
