import SlabHeat3D.NullVelocity
import SlabHeat3D.NullPatchRep

/-! # M3, pr:gap null space: base points with three distinct velocities

Paper (proof of Proposition pr:gap): "Choose `p` near zero with invertible
velocity derivative and `V(p)≠V(k)`. Move the last two legs slightly on the
local resonance surface, keeping the first two fixed. The last three
velocities can then be made pairwise distinct."
-/

namespace SlabHeat3D
open MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 200000
open scoped Topology Real ContDiff

variable {ν : ℝ}

theorem collisionChart_zero (k : FreeWaves) : collisionChart ν k 0=collisionPhase ν k := by
  rw [collisionChart]
  congr 1
  exact shiftWaves_zero k

theorem exchange_phase (c q : SlabWave) : collisionPhase ν (c,q,c)=0 := by
  simp only [collisionPhase,Fin.sum_univ_four,collisionWaves,collisionSigns,waveSign,
    Matrix.cons_val]
  rw [show c+q-c=q by abel]
  simp

/-- Chart points lie on the resonance surface. -/
theorem chartPoint_phase {k : FreeWaves} (C : RegularCollisionChart ν k) {z : CollisionBase}
    (h : (0,z) ∈ C.e.target) : collisionPhase ν (chartPoint C z)=0 := by
  classical
  have a := C.e.right_inv h
  rw [C.eq] at a
  have e := congrArg Prod.fst a
  simp only at e
  unfold chartPoint
  rw [if_pos h]
  exact e

theorem torusAngles_neg (w : RealTriple) : torusAngles (-w)=-torusAngles w := by
  simp [torusAngles]

/-- **Every first leg is the first leg of a base point with three distinct velocities.** -/
theorem good_base (p : 0<ν) (c : SlabWave) : ∃ b : FreeWaves,b.1=c ∧ collisionChart ν b 0=0 ∧
    legVel ν (b.1+b.2.1-b.2.2) ≠ legVel ν b.2.2 ∧ legVel ν b.2.1 ≠ legVel ν (b.1+b.2.1-b.2.2) ∧
      legVel ν b.2.1 ≠ legVel ν b.2.2 := by
  obtain ⟨W₀,hW₀,inj₀⟩ := velocity_injective_near_zero (ν:=ν) p
  set W := interior W₀
  have hW : W ∈ 𝓝 (0:RealTriple) := interior_mem_nhds.2 hW₀
  have inj : InjOn (fun y => legVel ν (torusAngles y)) W := inj₀.mono interior_subset
  obtain ⟨yp,hyp,hne⟩ : ∃ yp ∈ W,legVel ν (torusAngles yp) ≠ legVel ν c := by
    by_cases h : legVel ν (torusAngles 0)=legVel ν c
    · obtain ⟨ε,ε0,hε⟩ := Metric.mem_nhds_iff.1 hW
      have m : ((ε/2:ℝ),(0:ℝ),(0:ℝ)) ∈ Metric.ball (0:RealTriple) ε := by
        simp only [Metric.mem_ball,dist_zero_right,Prod.norm_def,norm_zero,Real.norm_eq_abs]
        rw [abs_of_pos (by linarith)]
        simp only [max_lt_iff]
        exact ⟨by linarith,ε0,ε0⟩
      refine ⟨_,hε m,fun e => ?_⟩
      have := inj (hε m) (mem_of_mem_nhds hW) (e.trans h.symm)
      have := congrArg Prod.fst this
      simp at this
      linarith
    · exact ⟨0,mem_of_mem_nhds hW,h⟩
  set q := torusAngles yp
  have qc : legVel ν ((c,q,c).1+(c,q,c).2.1-(c,q,c).2.2) ≠ legVel ν (c,q,c).2.2 := by
    simp only
    rwa [show c+q-c=q by abel]
  obtain ⟨j,C,eC,-⟩ := chart_third (k:=(c,q,c)) p qc (Metric.ball_mem_nhds (0:WaveOffsets) one_pos)
  obtain ⟨t0,s0⟩ := chart_center_target C (by rw [collisionChart_zero]; exact exchange_phase c q)
  let z : ℝ → CollisionBase := fun t => ((t,0),(0,0))
  have zc : Continuous z := by fun_prop
  have z0 : z 0=0 := rfl
  have pc : Continuous (fun t => ((0:ℝ),z t)) := continuous_const.prodMk zc
  have t0' : ((0:ℝ),z 0) ∈ C.e.target := by rw [z0]; exact t0
  have evt : ∀ᶠ t in 𝓝 (0:ℝ),((0:ℝ),z t) ∈ C.e.target :=
    pc.continuousAt.preimage_mem_nhds (C.e.open_target.mem_nhds t0')
  let w : ℝ → RealTriple := fun t => ins j ((C.e.symm (0,z t)).1,(z t).1)
  have wc : ContinuousAt w 0 := by
    have hs : ContinuousAt (fun t => C.e.symm (0,z t)) 0 :=
      ContinuousAt.comp (f:=fun t => ((0:ℝ),z t)) (x:=0) (C.e.continuousAt_symm t0') pc.continuousAt
    exact (ins j).continuous.continuousAt.comp
      ((continuous_fst.continuousAt.comp hs).prodMk (continuous_fst.comp zc).continuousAt)
  have w0 : w 0=0 := by
    simp only [w,z0]
    rw [s0]
    exact map_zero _
  have cp (t : ℝ) (ht : ((0:ℝ),z t) ∈ C.e.target) : chartPoint C (z t)=(c,q,c+torusAngles (w t)) := by
    rw [chartPoint_third eC ht]
    have : torusAngles (0:RealTriple)=0 := by simp [torusAngles]
    simp only [z,this,add_zero]
    rfl
  have V2 : ContinuousAt (fun t => legVel ν (c+torusAngles (w t))) 0 :=
    (legVel_shift_cont p c).continuousAt.comp wc
  have V3 : ContinuousAt (fun t => legVel ν (q+torusAngles (-w t))) 0 :=
    (legVel_shift_cont p q).continuousAt.comp wc.neg
  have tz : torusAngles (0:RealTriple)=0 := by simp [torusAngles]
  have A : ∀ᶠ t in 𝓝 (0:ℝ),legVel ν (c+torusAngles (w t)) ≠ legVel ν q :=
    V2.eventually_ne (by simpa [w0,tz] using hne.symm)
  have B : ∀ᶠ t in 𝓝 (0:ℝ),legVel ν (q+torusAngles (-w t))-legVel ν (c+torusAngles (w t)) ≠ 0 :=
    (V3.sub V2).eventually_ne (by simpa [w0,tz] using sub_ne_zero.2 hne)
  have mW : ∀ᶠ t in 𝓝 (0:ℝ),yp-w t ∈ W :=
    (continuousAt_const.sub wc).preimage_mem_nhds (show W ∈ 𝓝 (yp-w 0) by
      rw [w0,sub_zero]; exact isOpen_interior.mem_nhds hyp)
  obtain ⟨t,⟨ht,hA,hB,hm⟩,tn⟩ := ((evt.and (A.and (B.and mW))).filter_mono nhdsWithin_le_nhds |>.and
    (self_mem_nhdsWithin : {t : ℝ | t ≠ 0} ∈ 𝓝[≠] 0)).exists
  have b3 : c+q-(c+torusAngles (w t))=q+torusAngles (-w t) := by rw [torusAngles_neg]; abel
  have hC : legVel ν (q+torusAngles (-w t)) ≠ legVel ν q := by
    intro e
    have e' : legVel ν (torusAngles (yp-w t))=legVel ν (torusAngles yp) := by
      rw [sub_eq_add_neg,torusAngles_add]; exact e
    have := inj hm hyp e'
    have w0' : w t=0 := by
      have := congrArg (fun y => yp-y) this; simp at this; exact this
    have := congrArg (fun y => ((ins j).symm y).2.1) w0'
    simp [w,z] at this
    exact tn (Set.mem_singleton_iff.2 this)
  refine ⟨chartPoint C (z t),?_,?_,?_,?_,?_⟩
  · rw [cp t ht]
  · rw [collisionChart_zero]; exact chartPoint_phase C ht
  · rw [cp t ht]; simp only; rw [b3]; exact sub_ne_zero.1 hB
  · rw [cp t ht]; simp only; rw [b3]; exact hC.symm
  · rw [cp t ht]; exact hA.symm

theorem patch_open_mem {k : FreeWaves} (C : RegularCollisionChart ν k) :
    IsOpen (collisionPatch C) ∧ k ∈ collisionPatch C := by
  refine ⟨graphWave_open k C.E _ C.e.open_source,0,C.center,?_⟩
  simp only [graphWave,Function.comp_apply,map_zero,shiftWaves_zero]

/-- **Near every first leg, `F` agrees a.e. with a differentiable function.** -/
theorem local_rep (p : 0<ν) {F : SlabWave → ℝ} (hF : Integrable F waveLaw)
    (hFm : StronglyMeasurable F)
    (hnull : ∀ᵐ w ∂(regularResonance ν p : Measure FreeWaves),
      F w.1+F w.2.1-F w.2.2-F (w.1+w.2.1-w.2.2)=0) (c : SlabWave) :
    ∃ U ∈ 𝓝 (0:RealTriple),IsOpen U ∧ ∃ H : RealTriple → ℝ,DifferentiableOn ℝ H U ∧
      ∀ᵐ x ∂(volume.restrict U),F (c+torusAngles x)=H x := by
  obtain ⟨b,rfl,hb,v₁,v₂,v₃⟩ := good_base p c
  have r1 : (1:ℝ) ≤ π := by linarith [Real.two_le_pi]
  have N := Metric.ball_mem_nhds (0:WaveOffsets) (one_pos)
  obtain ⟨j₁,C₁,e₁,s₁⟩ := chart_third p v₁ N
  obtain ⟨j₂,C₂,e₂,s₂⟩ := chart_second p v₂ N
  have v₃' : legVel ν (swapTriple b).2.1 ≠
      legVel ν ((swapTriple b).1+(swapTriple b).2.1-(swapTriple b).2.2) := by
    simp only [swapTriple]
    rwa [show b.1+b.2.1-(b.1+b.2.1-b.2.2)=b.2.2 by abel]
  obtain ⟨j₃,C₃,e₃,s₃⟩ := chart_second p v₃' N
  obtain ⟨o₁,m₁⟩ := patch_open_mem C₁
  obtain ⟨o₂,m₂⟩ := patch_open_mem C₂
  obtain ⟨o₃,m₃⟩ := patch_open_mem C₃
  have oO : IsOpen (collisionPatch C₁ ∩ collisionPatch C₂ ∩ swapTriple ⁻¹' collisionPatch C₃) :=
    (o₁.inter o₂).inter (o₃.preimage swap_cont)
  obtain ⟨ε,ε0,hε⟩ := Metric.isOpen_iff.1 oO b ⟨⟨m₁,m₂⟩,m₃⟩
  set δ := min (ε/2) π
  have δ0 : 0<δ := lt_min (by linarith) Real.pi_pos
  have δπ : δ ≤ π := min_le_right _ _
  have δε : δ<ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hK : IsCompact (Metric.closedBall b δ) := Metric.isClosed_closedBall.isCompact
  have sub : Metric.closedBall b δ ⊆ _ := (Metric.closedBall_subset_ball δε).trans hε
  have hs : Function.support (cutoff b δ) ⊆ Metric.closedBall b δ := fun w hw =>
    Metric.mem_closedBall.2 (cutoff_support b δ0.le δπ hw).le
  exact local_rep_patch p hF hFm hnull hb one_pos r1 C₁ e₁ (by rw [e₁]; exact s₁) C₂ e₂
    (by rw [e₂]; exact s₂) C₃ e₃ (by rw [e₃]; exact s₃) hK (fun w h => (sub h).1.1)
    (fun w h => (sub h).1.2) (fun w h => by
      have := (sub h).2
      simpa only [mem_preimage,swap_twice w] using this) (cutoff_cont b δ) hs (cutoff_mem b δ)
    (fun k => (cutoff_lift b k δ).of_le (by simp)) (cutoff_center b δ0 δπ)

end
end SlabHeat3D
