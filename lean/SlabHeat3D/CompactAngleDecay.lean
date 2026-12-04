import SlabHeat3D.NonstationaryDecay
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion
open Set Filter

theorem AngleDecay.add {a b : AngularPoint → ℂ} (h : AngleDecay a) (k : AngleDecay b) :
    AngleDecay (fun p => a p+b p) := by
  obtain ⟨K,hk,c⟩ := h
  obtain ⟨M,hm,d⟩ := k
  refine ⟨K+M,add_pos hk hm,?_⟩
  intro u t ht
  obtain ⟨i,x⟩ := c u t ht
  obtain ⟨j,y⟩ := d u t ht
  have eq : angleWave u t (fun p => a p+b p)=angleWave u t a+angleWave u t b :=
    funext fun _ => mul_add _ _ _
  rw [eq]
  refine ⟨i.add j,?_⟩
  rw [integral_add' i j,add_mul]
  exact (norm_add_le _ _).trans (add_le_add x y)

structure DecayCut (χ : AngularPoint → ℂ) : Prop where
  smooth : ContDiff ℝ 3 χ
  decay : ∀ a, ContDiff ℝ 3 a → AngleDecay (fun x => a x*χ x)

theorem local_decay_cut (p : AngularPoint) (hm : 0<p.1.1) :
    ∃ χ, DecayCut χ ∧ χ =ᶠ[𝓝 p] (fun _ => 1) := by
  obtain ⟨η,k,h⟩ := local_angle_decay p hm
  let b : ContDiffBump p := ⟨η/4,η/2,by positivity,by linarith⟩
  let χ := fun x => (b x : ℂ)
  have sm : ContDiff ℝ 3 χ := Complex.ofRealCLM.contDiff.comp b.contDiff
  refine ⟨χ,⟨sm,?_⟩,?_⟩
  · intro a ha
    apply h _ (ha.mul sm)
    intro x hx
    have q : x ∈ tsupport (b : AngularPoint → ℝ) :=
      tsupport_comp_subset Complex.ofReal_zero _ (tsupport_mul_subset_right hx)
    rw [b.tsupport_eq,Metric.mem_closedBall] at q
    change dist x p≤η/2 at q
    exact Metric.mem_ball.mpr (by linarith)
  filter_upwards [b.eventuallyEq_one] with x hx
  exact (congrArg Complex.ofReal (show b x=1 from hx)).trans Complex.ofReal_one

theorem combine_decay_cuts (J : Finset AngularPoint) (χ : AngularPoint → AngularPoint → ℂ)
    (good : ∀ p ∈ J, DecayCut (χ p)) :
    ∃ P, DecayCut P ∧ ∀ p ∈ J, ∀ x, χ p x=1 → P x=1 := by
  classical
  induction J using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 0,⟨contDiff_const,?_⟩,by simp⟩
    intro a _
    simp only [mul_zero]
    exact angular_zero.decay
  | @insert o J _ ih =>
    obtain ⟨P,h,one⟩ := ih (fun p hp => good p (Finset.mem_insert_of_mem hp))
    have k := good o (Finset.mem_insert_self _ _)
    refine ⟨fun x => P x+(1-P x)*χ o x,⟨h.smooth.add ((contDiff_const.sub h.smooth).mul k.smooth),?_⟩,?_⟩
    · intro a ha
      have eq : (fun x => a x*(P x+(1-P x)*χ o x))=
          fun x => a x*P x+a x*(1-P x)*χ o x := by funext x; ring
      rw [eq]
      exact (h.decay a ha).add (k.decay _ (ha.mul (contDiff_const.sub h.smooth)))
    intro p hp x hx
    rcases Finset.mem_insert.mp hp with rfl|m
    · simp only [hx]; ring
    · simp [one p m x hx]

theorem compact_decay_cut {K : Set AngularPoint} (cp : IsCompact K)
    (pos : ∀ p ∈ K, 0<p.1.1) : ∃ P, DecayCut P ∧ ∀ p ∈ K, P p=1 := by
  classical
  choose! χ good one using (fun p hp => local_decay_cut p (pos p hp))
  let V := fun p => {x | χ p =ᶠ[𝓝 x] (fun _ => 1)}
  have near (p) (hp : p ∈ K) : V p ∈ 𝓝 p :=
    isOpen_setOf_eventually_nhds.mem_nhds (one p hp)
  obtain ⟨J,sub,cover⟩ := cp.elim_nhds_subcover V near
  obtain ⟨P,h,k⟩ := combine_decay_cuts J χ (fun p hp => good p (sub p hp))
  refine ⟨P,h,?_⟩
  intro p hp
  obtain ⟨x,hx,m⟩ := Set.mem_iUnion₂.mp (cover hp)
  exact k x hx p (show χ x =ᶠ[𝓝 p] (fun _ => 1) from m).self_of_nhds

theorem compact_angle_decay {a : AngularPoint → ℂ} (sm : ContDiff ℝ 3 a)
    (cp : HasCompactSupport a) (pos : ∀ p ∈ tsupport a, 0<p.1.1) : AngleDecay a := by
  obtain ⟨P,h,one⟩ := compact_decay_cut cp pos
  have eq : (fun x => a x*P x)=a := by
    funext x
    by_cases k : x ∈ tsupport a
    · rw [one x k,mul_one]
    simp [image_eq_zero_of_notMem_tsupport k]
  exact eq ▸ h.decay a sm
end Dispersion

end
end SlabHeat3D
