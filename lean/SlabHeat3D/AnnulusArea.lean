import SlabHeat3D.GradientPatch
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion

open Set
open scoped ENNReal

theorem square_volume (x : Direction) {r : ℝ} (hr : 0≤r) :
    volume (Metric.closedBall x r)=ENNReal.ofReal ((2*r)^2) := by
  have e : Metric.closedBall x r =
      Metric.closedBall x.1 r ×ˢ Metric.closedBall x.2 r := by
    ext y
    simp [Metric.mem_closedBall,Prod.dist_eq]
  rw [e,Real.closedBall_eq_Icc,Real.closedBall_eq_Icc,Measure.volume_eq_prod,
    Measure.prod_prod,Real.volume_Icc,Real.volume_Icc]
  rw [show x.1+r-(x.1-r)=2*r by ring,show x.2+r-(x.2-r)=2*r by ring,
    pow_two,ENNReal.ofReal_mul (show 0≤2*r by positivity)]

theorem diameter_area {S : Set Direction} {D : ℝ} (hd : 0≤D)
    (h : ∀ x ∈ S, ∀ y ∈ S, ‖y-x‖≤D) :
    volume S≤ENNReal.ofReal ((2*D)^2) := by
  rcases S.eq_empty_or_nonempty with e|⟨x,hx⟩
  · simp [e]
  rw [←square_volume x hd]
  exact measure_mono fun y hy => by
    rw [Metric.mem_closedBall,dist_eq_norm]
    exact h x hx y hy

/-- One fixed covering number works at every radius, with no dependence
on the number or location of critical points. -/
theorem annulus_cover :
    ∃ N : ℕ, ∀ (o : Direction) (r D : ℝ), 0<r → 0≤D →
      ∀ S : Set Direction, (∀ x ∈ S, ‖x-o‖≤2*r) →
      (∀ x ∈ S, ∀ y ∈ S, ‖y-x‖≤r/32 → ‖y-x‖≤D) →
      volume S≤ENNReal.ofReal ((N:ℝ)*(2*D)^2) := by
  classical
  obtain ⟨J,hJ⟩ := (isCompact_closedBall (0:Direction) 2).elim_finite_subcover
    (fun a : Direction => Metric.ball a (1/64)) (fun _ => Metric.isOpen_ball)
    (fun x _ => mem_iUnion.mpr ⟨x,Metric.mem_ball_self (by norm_num)⟩)
  refine ⟨J.card,?_⟩
  intro o r D hr hd S hs sep
  let F := fun x : Direction => r⁻¹ • (x-o)
  let U := fun a => {x ∈ S | F x ∈ Metric.ball a (1/64)}
  have cover : S ⊆ ⋃ a ∈ J, U a := by
    intro x hx
    have k : F x ∈ Metric.closedBall (0:Direction) 2 := by
      rw [Metric.mem_closedBall,dist_zero_right]
      simp only [F,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hr]
      rw [inv_mul_le_iff₀ hr]
      linarith only [hs x hx]
    obtain ⟨a,ha,g⟩ := mem_iUnion₂.mp (hJ k)
    exact mem_iUnion₂.mpr ⟨a,ha,hx,g⟩
  have bound (a : Direction) : volume (U a)≤ENNReal.ofReal ((2*D)^2) := by
    apply diameter_area hd
    rintro x ⟨hx,h⟩ y ⟨hy,k⟩
    apply sep x hx y hy
    have t : dist (F y) (F x)≤1/32 := by
      have l := dist_triangle (F y) a (F x)
      rw [dist_comm a] at l
      rw [Metric.mem_ball] at h k
      linarith only [l,h,k]
    rw [dist_eq_norm] at t
    simp only [F,←smul_sub,sub_sub_sub_cancel_right,norm_smul,Real.norm_eq_abs,
      abs_inv,abs_of_pos hr] at t
    rw [inv_mul_le_iff₀ hr] at t
    linarith only [t]
  calc
    _ ≤ ∑ a ∈ J, volume (U a) := (measure_mono cover).trans (measure_biUnion_finset_le J U)
    _ ≤ ∑ _a ∈ J, ENNReal.ofReal ((2*D)^2) := sum_le_sum fun a _ => bound a
    _ = _ := by simp [ENNReal.ofReal_mul]

end Dispersion

end
end SlabHeat3D
