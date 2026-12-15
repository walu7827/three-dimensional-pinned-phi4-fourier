import SlabHeat3D.NullAxes
import SlabHeat3D.DispersionDetOrigin
import SlabHeat3D.NullLocal

/-! # M3, pr:gap null space: the leg velocity near zero

Paper (proof of Proposition pr:gap): "Choose `p` near zero with invertible
velocity derivative." The Hessian at the origin has determinant `ν⁻³`, so
by the inverse function theorem the velocity is injective near zero.
-/

namespace SlabHeat3D
open MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 200000
open scoped Topology Real ContDiff

variable {ν : ℝ}

/-- The velocity in a translated angular chart. -/
theorem legVel_shift (a : SlabWave) (y : RealTriple) :
    legVel ν (a+torusAngles y)=fderiv ℝ (legChart ν a) y := by
  have e : legChart ν (a+torusAngles y)=fun x => legChart ν a (y+x) := by
    funext x
    simp only [legChart,torusAngles_add,add_assoc]
  rw [legVel,e,fderiv_comp_add_left,add_zero]

theorem legVel_shift_cont (p : 0<ν) (a : SlabWave) :
    Continuous (fun y : RealTriple => legVel ν (a+torusAngles y)) := by
  simp_rw [legVel_shift]
  exact (leg_chart_smooth p a).continuous_fderiv (by simp)

theorem legVel_origin (y : RealTriple) :
    legVel ν (torusAngles y)=fderiv ℝ (Dispersion.wave (ν^2)) y := by
  have e : legChart ν (torusAngles y)=fun x => Dispersion.wave (ν^2) (y+x) := by
    funext x
    rw [←dispersion_angle]
    simp [legChart,torusAngles]
  rw [legVel,e,fderiv_comp_add_left,add_zero]

/-- **The velocity is injective near zero.** -/
theorem velocity_injective_near_zero (p : 0<ν) :
    ∃ W ∈ 𝓝 (0:RealTriple),InjOn (fun y => legVel ν (torusAngles y)) W := by
  set w := Dispersion.wave (ν^2)
  have q : 0<ν^2 := sq_pos_of_pos p
  have dw : ContDiff ℝ ⊤ (fderiv ℝ w) := (angular_wave_analytic q).fderiv_right le_top
  set Hs := fderiv ℝ (fderiv ℝ w) 0
  have h2 : HasStrictFDerivAt (fderiv ℝ w) Hs 0 := dw.contDiffAt.hasStrictFDerivAt (by simp)
  let A (e : RealTriple) := (ContinuousLinearMap.apply ℝ ℝ e).comp Hs
  have hA (e : RealTriple) : HasStrictFDerivAt (fun y => fderiv ℝ w y e) (A e) 0 :=
    (ContinuousLinearMap.apply ℝ ℝ e).hasStrictFDerivAt.comp 0 h2
  set e₁ : RealTriple := (1,0,0)
  set e₂ : RealTriple := (0,1,0)
  set e₃ : RealTriple := (0,0,1)
  let g := fun y => (fderiv ℝ w y e₁,fderiv ℝ w y e₂,fderiv ℝ w y e₃)
  let L := (A e₁).prod ((A e₂).prod (A e₃))
  have hg : HasStrictFDerivAt g L 0 := (hA e₁).prodMk ((hA e₂).prodMk (hA e₃))
  -- the Hessian matrix
  have M (i j : Fin 3) : dispersionHessian ν 0 i j=Hs (waveDirection i) (waveDirection j) := by
    have := dispersion_angle_hessian ν 0 i j
    rwa [show torusAngles 0=0 by simp [torusAngles]] at this
  have det : (dispersionHessian ν 0).det≠0 := by
    rw [dispersion_det_origin p]; positivity
  have inj : Function.Injective L := by
    intro u v huv
    rw [←sub_eq_zero]
    set d := u-v
    have h0 : L d=0 := by rw [map_sub,huv,sub_self]
    have hd : d=d.1 • e₁+d.2.1 • e₂+d.2.2 • e₃ := by
      ext <;> simp [e₁,e₂,e₃]
    have col (j : Fin 3) : Hs d (waveDirection j)=0 := by
      simp only [L,ContinuousLinearMap.prod_apply,Prod.mk_eq_zero,A,
        ContinuousLinearMap.comp_apply,ContinuousLinearMap.apply_apply] at h0
      fin_cases j
      · exact h0.1
      · exact h0.2.1
      · exact h0.2.2
    have v0 : Matrix.vecMul ![d.1,d.2.1,d.2.2] (dispersionHessian ν 0)=0 := by
      funext j
      simp only [Matrix.vecMul,dotProduct,Fin.sum_univ_three,M,Matrix.cons_val_zero,
        Matrix.cons_val_one,Matrix.cons_val_two,Pi.zero_apply]
      have := col j
      rw [hd] at this
      simp only [map_add,map_smul,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
        smul_eq_mul] at this
      simpa [waveDirection,e₁,e₂,e₃] using this
    have z := Matrix.eq_zero_of_vecMul_eq_zero det v0
    have z1 := congrFun z 0
    have z2 := congrFun z 1
    have z3 := congrFun z 2
    simp at z1 z2 z3
    ext <;> simp [z1,z2,z3]
  let Le := (LinearEquiv.ofInjectiveEndo (L : RealTriple →ₗ[ℝ] RealTriple) inj).toContinuousLinearEquiv
  have hL : (Le : RealTriple →L[ℝ] RealTriple)=L := by ext <;> rfl
  have hg' : HasStrictFDerivAt g (Le : RealTriple →L[ℝ] RealTriple) 0 := hL ▸ hg
  refine ⟨(hg'.toOpenPartialHomeomorph g).source,
    (hg'.toOpenPartialHomeomorph g).open_source.mem_nhds hg'.mem_toOpenPartialHomeomorph_source,?_⟩
  intro x hx y hy hxy
  apply (hg'.toOpenPartialHomeomorph g).injOn hx hy
  simp only [hg'.toOpenPartialHomeomorph_coe]
  have h' : fderiv ℝ w x=fderiv ℝ w y := by
    have := hxy
    simp only [legVel_origin] at this
    exact this
  simp only [g,h']

end
end SlabHeat3D
