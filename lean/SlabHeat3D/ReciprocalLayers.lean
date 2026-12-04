import SlabHeat3D.AngularChart
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion

open Set
open scoped ENNReal

theorem bounded_piece {S : Set Direction} {g : Direction → ℂ} {A B : ℝ} (ha : 0≤A)
    (h : ∀ x ∈ S, ‖g x‖≤A) (v : volume S≤ENNReal.ofReal B) :
    (∫⁻ x in S, ENNReal.ofReal ‖g x‖)≤ENNReal.ofReal (A*B) := by
  rw [ENNReal.ofReal_mul ha]
  have e : (∫⁻ x in S, ENNReal.ofReal ‖g x‖)≤∫⁻ _x in S, ENNReal.ofReal A :=
    setLIntegral_mono measurable_const (fun x hx => ENNReal.ofReal_le_ofReal (h x hx))
  rw [lintegral_const,Measure.restrict_apply_univ] at e
  exact e.trans (mul_le_mul_right v _)

/-- With linear sublevel area the first reciprocal costs one constant
per dyadic layer. The finite lower cutoff is essential here. -/
theorem reciprocal_layers {S : Set Direction} {g : Direction → ℂ} {D : Direction → ℝ}
    {a A K : ℝ} (ha : 0<a) (hA : 0≤A) (hk : 0≤K)
    (low : ∀ x ∈ S, a≤D x) (bound : ∀ x ∈ S, ‖g x‖≤A/D x)
    (area : ∀ L : ℝ, 0<L → volume {x ∈ S | D x≤L}≤ENNReal.ofReal (K*L)) (n : ℕ) :
    (∫⁻ x in {x ∈ S | D x≤2^n*a}, ENNReal.ofReal ‖g x‖)≤
      ENNReal.ofReal ((1+2*(n:ℝ))*A*K) := by
  induction n with
  | zero =>
    simp only [pow_zero,one_mul,Nat.cast_zero,mul_zero,add_zero]
    rw [show A*K=A/a*(K*a) by field_simp]
    exact bounded_piece (by positivity) (fun x hx =>
      (bound x hx.1).trans (div_le_div_of_nonneg_left hA ha (low x hx.1))) (area a ha)
  | succ n ih =>
    let L := (2:ℝ)^n*a
    have hp : 0<L := by unfold L; positivity
    let U := {x ∈ S | D x≤L}
    let V := {x ∈ S | D x≤2*L}
    have v : (∫⁻ x in V \ U, ENNReal.ofReal ‖g x‖)≤ENNReal.ofReal (2*A*K) := by
      rw [show 2*A*K=A/L*(K*(2*L)) by field_simp]
      apply bounded_piece (by positivity) _ ((measure_mono diff_subset).trans
        (area (2*L) (by positivity)))
      intro x hx
      have l : L≤D x := le_of_not_ge (fun e => hx.2 ⟨hx.1.1,e⟩)
      exact (bound x hx.1.1).trans (div_le_div_of_nonneg_left hA hp l)
    have sub : V ⊆ U ∪ (V \ U) := fun x hx => by
      by_cases e : x ∈ U
      · exact Or.inl e
      · exact Or.inr ⟨hx,e⟩
    rw [show (2:ℝ)^(n+1)*a=2*L by unfold L; ring]
    apply ((lintegral_mono_set sub).trans (lintegral_union_le _ _ _)).trans
    apply (add_le_add ih v).trans
    rw [←ENNReal.ofReal_add (by positivity) (by positivity),Nat.cast_succ]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

def gradDen (a : ℝ) (G : Direction → Direction) (x : Direction) :=
  a^4+(G x).1^2+(G x).2^2

theorem grad_den_low (a : ℝ) (G : Direction → Direction) (x : Direction) :
    a^4≤gradDen a G x ∧ ‖G x‖^2≤gradDen a G x := by
  unfold gradDen
  constructor
  · linarith only [sq_nonneg (G x).1,sq_nonneg (G x).2]
  · linarith only [plane_norm_sq (G x),show 0≤a^4 by positivity]

theorem clipped_area :
    ∃ K : ℝ, 0<K ∧ ∀ (G : Direction → Direction) (o : Direction) (S : Set Direction)
      (a R : ℝ), 0<R → SeparatedOn G o S →
      (∀ x ∈ S, R≤‖x-o‖ ∧ ‖x-o‖≤2*R) →
      ∀ L : ℝ, 0<L → volume {x ∈ S | min (gradDen a G x) (R^4)≤L}≤
        ENNReal.ofReal (K/R^2*L) := by
  obtain ⟨K,hk,area⟩ := gradient_shell_area
  refine ⟨K+16,by positivity,?_⟩
  intro G o S a R hr sep shell L hl
  by_cases h : R^4≤L
  · have sub : {x ∈ S | min (gradDen a G x) (R^4)≤L} ⊆ Metric.closedBall o (2*R) := by
      intro x hx
      rw [Metric.mem_closedBall,dist_eq_norm]
      exact (shell x hx.1).2
    apply (measure_mono sub).trans
    rw [square_volume _ (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    apply le_trans _ (mul_le_mul_of_nonneg_left h (by positivity : 0≤(K+16)/R^2))
    field_simp
    nlinarith [mul_nonneg hk (sq_nonneg R)]
  · have v := area G o 0 {x ∈ S | min (gradDen a G x) (R^4)≤L} R 1 (L/R)
      hr zero_lt_one (by positivity) (fun x hx => sep x hx.1) (by
        intro x hx
        refine ⟨(shell x hx.1).1,(shell x hx.1).2,?_⟩
        rw [sub_zero,one_mul]
        have e := (min_le_iff.mp hx.2).resolve_right h
        apply ((grad_den_low a G x).2.trans e).trans
        simpa [hr.ne'] using mul_le_mul_of_nonneg_left (shell x hx.1).1
          (show 0≤L/R by positivity))
    apply v.trans
    apply ENNReal.ofReal_le_ofReal
    field_simp
    linarith

end Dispersion

end
end SlabHeat3D
