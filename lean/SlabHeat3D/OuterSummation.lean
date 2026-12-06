import SlabHeat3D.ReciprocalLayers
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion

open Set
open scoped ENNReal

theorem shell_weights (C : ℝ) :
    HasSum (fun n : ℕ => (1+8*(n:ℝ))*C/(2:ℝ)^n) (18*C) := by
  have h := hasSum_coe_mul_geometric_of_norm_lt_one (r := (1:ℝ)/2) (by norm_num)
  have g := summable_geometric_two.hasSum
  rw [tsum_geometric_two] at g
  convert (g.add (h.mul_left 8)).mul_right C using 1
  · funext n
    simp only [one_div,inv_pow]
    ring
  · ring

theorem outer_summation :
    ∃ K : ℝ, 0<K ∧ ∀ (G : Direction → Direction) (o : Direction) (S : Set Direction)
      (a M : ℝ) (g : Direction → ℂ), 0<a → 0≤M → SeparatedOn G o S →
      (∀ x ∈ S, a≤‖x-o‖) →
      (∀ x ∈ S, ‖g x‖≤M*‖x-o‖/min (gradDen a G x) (‖x-o‖^4)) →
      (∫⁻ x in S, ENNReal.ofReal ‖g x‖)≤ENNReal.ofReal (K*M/a) := by
  obtain ⟨K,hk,area⟩ := clipped_area
  refine ⟨36*K,by positivity,?_⟩
  intro G o S a M g ha hm sep low bound
  let r := fun n : ℕ => (2:ℝ)^n*a
  let U := fun n => {x ∈ S | r n≤‖x-o‖ ∧ ‖x-o‖≤2*r n}
  have cover : S ⊆ ⋃ n, U n := by
    intro x hx
    obtain ⟨n,l,j⟩ := exists_nat_pow_near ((one_le_div ha).mpr (low x hx))
      (show (1:ℝ)<2 by norm_num)
    rw [le_div_iff₀ ha] at l
    rw [div_lt_iff₀ ha,pow_succ] at j
    exact mem_iUnion.mpr ⟨n,hx,l,by unfold r; linarith only [j]⟩
  let C := 2*K*M/a
  have term (n : ℕ) : (∫⁻ x in U n, ENNReal.ofReal ‖g x‖)≤
      ENNReal.ofReal ((1+8*(n:ℝ))*C/(2:ℝ)^n) := by
    let R := r n
    have hr : 0<R := by unfold R r; positivity
    have hR : a≤R := by
      simpa using mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num : (1:ℝ)≤2) (n := n)) ha.le
    let D := fun x => min (gradDen a G x) (R^4)
    have hd (x) : a^4≤D x :=
      le_min (grad_den_low a G x).1 (pow_le_pow_left₀ ha.le hR 4)
    have b (x) (hx : x ∈ U n) : ‖g x‖≤(2*M*R)/D x := by
      apply (bound x hx.1).trans
      have k : 0<D x := lt_of_lt_of_le (by positivity : 0<a^4) (hd x)
      apply le_trans (div_le_div_of_nonneg_left (by positivity : 0≤M*‖x-o‖) k
        (min_le_min_left _ (pow_le_pow_left₀ hr.le hx.2.1 4)))
      apply div_le_div_of_nonneg_right _ k.le
      · have l := mul_le_mul_of_nonneg_left hx.2.2 hm
        change M*‖x-o‖≤2*M*r n
        linarith only [l]
    have v := area G o (U n) a R hr (fun x hx => sep x hx.1) (fun _ hx => hx.2)
    have l := reciprocal_layers (a := a^4) (by positivity) (by positivity : 0≤2*M*R)
      (by positivity : 0≤K/R^2) (fun x _ => hd x) b v (4*n)
    have sub : U n ⊆ {x ∈ U n | D x≤2^(4*n)*a^4} := by
      intro x hx
      refine ⟨hx,(min_le_right _ _).trans ?_⟩
      unfold R r
      rw [mul_pow,show 4*n=n*4 by omega,pow_mul]
    apply ((lintegral_mono_set sub).trans l).trans
    apply ENNReal.ofReal_le_ofReal
    apply le_of_eq
    push_cast
    unfold C R r
    field_simp
    ring
  let w := fun n : ℕ => (1+8*(n:ℝ))*C/(2:ℝ)^n
  have hw : HasSum w (18*C) := shell_weights C
  apply ((lintegral_mono_set cover).trans (lintegral_iUnion_le _ _)).trans
  apply (ENNReal.tsum_le_tsum term).trans
  rw [←ENNReal.ofReal_tsum_of_nonneg (f := w) (by intro n; unfold w C; positivity)
    hw.summable,hw.tsum_eq]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by unfold C; ring))

end Dispersion

end
end SlabHeat3D
