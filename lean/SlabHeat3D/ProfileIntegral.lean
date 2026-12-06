import SlabHeat3D.ProfileWeight
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion

open Set

def SquareFamily (F : Direction → ℝ) (s L : ℝ) : Prop :=
  ∀ o : Direction, ‖o‖≤1 → ∃ y ρ e n j, SquarePatch F s y ρ o e n j L

def profileWave (F : Direction → ℝ) (τ : ℝ) (o : Direction) (R : ℝ)
    (a p : Direction → ℂ) (y : Direction) := carrier τ (F y)*profileWeight o R a p y

def ProfileEstimate (s L : ℝ) (p : Direction → ℂ) (K : ℝ) : Prop :=
  ∀ {F τ b δ u A a o R}, SquareFamily F s L → 1≤τ → PatchAmplitude b δ u A a →
    0≤A → 0<R → R≤1 →
    Integrable (profileWave F τ o R a p) ∧
      ‖∫ y, profileWave F τ o R a p y‖≤K*A*τ^(-((2:ℝ)/3))

theorem profile_local {s L : ℝ} (hs : 0<s) (hl : 0<L)
    {p : Direction → ℂ} (hp : ContDiff ℝ 1 p) {v : Direction} (hv : ‖v‖≤1)
    (sub : tsupport p ⊆ Metric.closedBall v (L/1024)) :
    ∃ K, 0<K ∧ ProfileEstimate s L p K := by
  obtain ⟨B,hb,amp⟩ := profile_weight hp
  refine ⟨squareCost s L*B,mul_pos (square_cost_pos hs hl) hb,?_⟩
  intro F τ b δ u A a o R family ht ha pos hr le
  obtain ⟨y,ρ,e,n,j,H⟩ := family v hv
  have w := amp ha pos o R hr le
  have k : tsupport (profileWeight o R a p) ⊆ Metric.closedBall v (L/1024) :=
    fun _ h => sub (tsupport_mul_subset_right h)
  rw [mul_assoc (squareCost s L) B A]
  exact ⟨H.integrable w.smooth k τ,square_decay H hs ht (mul_nonneg hb.le pos) w k⟩

theorem profile_add {s L K M : ℝ} {p q : Direction → ℂ}
    (a : ProfileEstimate s L p K) (b : ProfileEstimate s L q M) :
    ProfileEstimate s L (fun x => p x+q x) (K+M) := by
  intro F τ c δ u A w o R h ht hw pos hr le
  obtain ⟨i,d⟩ := a (o := o) h ht hw pos hr le
  obtain ⟨j,f⟩ := b (o := o) h ht hw pos hr le
  have eq : profileWave F τ o R w (fun x => p x+q x)=
      profileWave F τ o R w p+profileWave F τ o R w q := by
    ext x
    simp only [profileWave,profileWeight,Pi.add_apply,mul_add]
  rw [eq]
  refine ⟨i.add j,?_⟩
  rw [integral_add' i j,add_mul,add_mul]
  exact (norm_add_le _ _).trans (add_le_add d f)

theorem profile_empty (s L : ℝ) : ProfileEstimate s L (fun _ => 0) 1 := by
  intro F τ c δ u A w o R _ ht _ pos _ _
  have t : 0<τ := by linarith
  unfold profileWave profileWeight
  simp only [mul_zero,integral_zero,norm_zero]
  exact ⟨integrable_zero _ _ _,by positivity⟩

end Dispersion

end
end SlabHeat3D
