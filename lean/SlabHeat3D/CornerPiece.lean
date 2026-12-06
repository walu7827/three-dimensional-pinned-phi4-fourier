import SlabHeat3D.CornerSet
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion

open Set Filter
open scoped ContDiff

structure AngularPiece (a : AngularPoint → ℂ) : Prop where
  smooth : ContDiff ℝ ∞ a
  compact : HasCompactSupport a
  inside : ∀ p ∈ tsupport a, p.2 ∈ openAngles
  decay : ∃ C : ℝ, 0<C ∧ ∀ u t, 0<t → Integrable (angleWave u t a) ∧
    ‖∫ y, angleWave u t a y‖≤C*t^(-((7:ℝ)/6))

theorem angular_zero : AngularPiece (fun _ => 0) := by
  refine ⟨contDiff_const,?_,?_,1,one_pos,?_⟩
  · simp [HasCompactSupport]
  · simp
  intro u t ht
  unfold angleWave
  simp only [mul_zero,integral_zero,norm_zero]
  exact ⟨integrable_zero _ _ _,by positivity⟩

theorem AngularPiece.add {a b : AngularPoint → ℂ} (ha : AngularPiece a) (hb : AngularPiece b) :
    AngularPiece (fun p => a p+b p) := by
  obtain ⟨K,hk,k⟩ := ha.decay
  obtain ⟨M,hm,m⟩ := hb.decay
  refine ⟨ha.smooth.add hb.smooth,ha.compact.add hb.compact,?_,K+M,add_pos hk hm,?_⟩
  · intro p hp
    exact (tsupport_add a b hp).elim (ha.inside p) (hb.inside p)
  intro u t ht
  obtain ⟨i,c⟩ := k u t ht
  obtain ⟨j,d⟩ := m u t ht
  have e : angleWave u t (fun p => a p+b p)=angleWave u t a+angleWave u t b :=
    funext fun _ => mul_add _ _ _
  rw [e]
  refine ⟨i.add j,?_⟩
  rw [integral_add' i j,add_mul]
  exact (norm_add_le _ _).trans (add_le_add c d)

theorem corner_piece {a d : ℝ} (ha : 0<a) (p : AngularPoint) (hp : p ∈ cornerSet a d) :
    ∃ χ : AngularPoint → ℂ, χ =ᶠ[𝓝 p] (fun _ => 1) ∧
      ∀ g : AngularPoint → ℂ, ContDiff ℝ ∞ g → AngularPiece (fun x => g x*χ x) := by
  obtain ⟨m,z,v,r⟩ := hp
  have pos := ha.trans_le m.1
  obtain ⟨η,he,decay⟩ := rank_one_angle_decay pos v r
  have inside := corner_interior z ((small_rank_iff pos _).mp r)
  have op : IsOpen openAngles := isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo)
  have near : ∀ᶠ x in 𝓝 p, x.2 ∈ openAngles := continuous_snd.continuousAt
    |>.tendsto.eventually (op.mem_nhds inside)
  obtain ⟨s,hs,good⟩ := Metric.eventually_nhds_iff.mp near
  let R := min s η
  have hR : 0<R := lt_min hs he
  let b : ContDiffBump p := ⟨R/4,R/2,by positivity,by linarith⟩
  let χ := fun x => (b x : ℂ)
  have sub (x) (hx : x ∈ tsupport (b : AngularPoint → ℝ)) : dist x p<R := by
    rw [b.tsupport_eq,Metric.mem_closedBall] at hx
    change dist x p≤R/2 at hx
    linarith
  refine ⟨χ,?_,?_⟩
  · filter_upwards [b.eventuallyEq_one] with x hx
    exact (congrArg Complex.ofReal (show b x=1 from hx)).trans Complex.ofReal_one
  intro g hg
  have sm : ContDiff ℝ ∞ (fun x => g x*χ x) :=
    hg.mul (Complex.ofRealCLM.contDiff.comp b.contDiff)
  have cp : HasCompactSupport χ := b.hasCompactSupport.comp_left Complex.ofReal_zero
  have k (x) (hx : x ∈ tsupport (fun y => g y*χ y)) : dist x p<R :=
    sub x (tsupport_comp_subset Complex.ofReal_zero _ (tsupport_mul_subset_right hx))
  exact ⟨sm,cp.mul_left,fun x hx => good ((lt_min_iff.mp (k x hx)).1),
    decay _ (sm.of_le (WithTop.coe_le_coe.mpr (show (2:ℕ∞)≤⊤ from le_top))) (fun x hx => Metric.mem_ball.mpr (lt_min_iff.mp (k x hx)).2)⟩

end Dispersion

end
end SlabHeat3D
