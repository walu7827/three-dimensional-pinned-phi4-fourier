import SlabHeat3D.ProfileIntegral
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion

open Set

structure InnerProfile (p : Direction → ℂ) : Prop where
  smooth : ContDiff ℝ 1 p
  residual : ∀ x, ‖1-p x‖≤1
  outside : ∀ x, 2<‖x‖ → p x=0

/-- Add only the portion left uncovered by earlier cutoffs. -/
theorem finite_profile {s L : ℝ} (hs : 0<s) (hl : 0<L) (le : L≤1)
    (J : Finset Direction) (centers : ∀ o ∈ J, ‖o‖≤1) :
    ∃ p K, InnerProfile p ∧ 0<K ∧ ProfileEstimate s L p K ∧
      ∀ o ∈ J, ∀ x, ‖x-o‖≤L/1024/2 → p x=1 := by
  classical
  induction J using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => 0,1,⟨contDiff_const,by simp,by simp⟩,one_pos,profile_empty s L,by simp⟩
  | @insert o J _ ih =>
    obtain ⟨p,K,hp,hk,b,one⟩ := ih (fun v hv => centers v (Finset.mem_insert_of_mem hv))
    have ho := centers o (Finset.mem_insert_self _ _)
    let r := L/1024/2
    have hr : 0<r := by unfold r; positivity
    let q := fun x => (1-p x)*cut o r x
    have sm : ContDiff ℝ 1 q := (contDiff_const.sub hp.smooth).mul (cut_smooth _ _ 1)
    have sub : tsupport q ⊆ Metric.closedBall o (L/1024) := by
      rw [show L/1024=2*r by unfold r; ring]
      exact fun _ hx => (cut_support o hr).1 (tsupport_mul_subset_right hx)
    obtain ⟨M,hm,d⟩ := profile_local hs hl sm ho sub
    refine ⟨fun x => p x+q x,K+M,⟨hp.smooth.add sm,?_,?_⟩,add_pos hk hm,profile_add b d,?_⟩
    · intro x
      rw [show 1-(p x+q x)=(1-p x)*(1-cut o r x) by unfold q; ring,norm_mul]
      exact mul_le_one₀ (hp.residual x) (norm_nonneg _) (cut_bounds o hr x).2.1
    · intro x hx
      have far : 2*r≤‖x-o‖ := by
        unfold r
        linarith only [le,ho,hx,norm_le_norm_sub_add x o]
      simp only [q,hp.outside x hx,(cut_bounds o hr x).2.2.2 far,mul_zero,add_zero]
    · intro v hv x hx
      rcases Finset.mem_insert.mp hv with rfl|k
      · dsimp only [q]
        rw [(cut_bounds _ hr x).2.2.1 hx]
        ring
      · simp [q,one v k x hx]

theorem inner_profile {s L : ℝ} (hs : 0<s) (hl : 0<L) (le : L≤1) :
    ∃ p K, InnerProfile p ∧ 0<K ∧ ProfileEstimate s L p K ∧
      ∀ x, ‖x‖≤1 → p x=1 := by
  obtain ⟨J,hJ,cover⟩ := (isCompact_closedBall (0:Direction) 1).elim_nhds_subcover
    (fun x => Metric.ball x (L/1024/2)) (fun _ _ => Metric.ball_mem_nhds _ (by positivity))
  obtain ⟨p,K,h,k,b,one⟩ := finite_profile hs hl le J
    (fun o ho => by simpa [Metric.mem_closedBall] using hJ o ho)
  refine ⟨p,K,h,k,b,?_⟩
  intro x hx
  obtain ⟨o,ho,hx⟩ := Set.mem_iUnion₂.mp (cover (by simpa [Metric.mem_closedBall] using hx))
  exact one o ho x (by simpa [Metric.mem_ball,dist_eq_norm] using (Metric.mem_ball.mp hx).le)

end Dispersion

end
end SlabHeat3D
