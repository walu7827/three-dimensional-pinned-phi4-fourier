import SlabHeat3D.NullExchange
import SlabHeat3D.NullVelocity
import SlabHeat3D.GapTriangle
import SlabHeat3D.GapPeriodic

/-! # M3, pr:gap null space: `f^♯=cΩ+d`

Paper (proof of Proposition pr:gap): "On a noncollinear triangle of
velocities the three proportionality factors agree by addition. Comparing
any other velocity with two vertices gives `∇f^♯=cV+b`. Periodicity forces
`b=0`. Thus `f^♯=cΩ+d`."
-/

namespace SlabHeat3D
open MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 200000
open scoped Topology Real ContDiff

variable {ν : ℝ}

/-- The lifted function and its derivative. -/
theorem lift_hasFDeriv {Q : SlabWave → ℝ}
    (hQ : ∀ a,DifferentiableAt ℝ (fun t => Q (a+torusAngles t)) 0) (y : RealTriple) :
    HasFDerivAt (fun x => Q (torusAngles x)) (liftDeriv Q (torusAngles y)) y := by
  have h := (hQ (torusAngles y)).hasFDerivAt
  have s : HasFDerivAt (fun x : RealTriple => x-y) (ContinuousLinearMap.id ℝ RealTriple) y :=
    (hasFDerivAt_id y).sub_const y
  have h' : HasFDerivAt (fun t => Q (torusAngles y+torusAngles t)) (liftDeriv Q (torusAngles y)) (y-y) := by
    rw [sub_self]; exact h
  have c := HasFDerivAt.comp (f:=fun x : RealTriple => x-y) y h' s
  simp only [ContinuousLinearMap.comp_id] at c
  refine c.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
  simp only [Function.comp_def,←torusAngles_add,add_sub_cancel]

/-- The three lattice periods. -/
def latticePeriod (j : Fin 3) : RealTriple :=
  ![((2*π:ℝ),(0:ℝ),(0:ℝ)),((0:ℝ),(2*π:ℝ),(0:ℝ)),((0:ℝ),(0:ℝ),(2*π:ℝ))] j

theorem torusAngles_period (y : RealTriple) (j : Fin 3) :
    torusAngles (y+latticePeriod j)=torusAngles y := by
  rw [torusAngles_add]
  have : torusAngles (latticePeriod j)=0 := by
    fin_cases j <;> simp [latticePeriod,torusAngles,AddCircle.coe_period]
  rw [this,add_zero]

theorem period_span (L : RealTriple →L[ℝ] ℝ) (h : ∀ j,L (latticePeriod j)=0) : L=0 := by
  have pi0 : (2*π:ℝ) ≠ 0 := by positivity
  have h0 := h 0; have h1 := h 1; have h2 := h 2
  simp only [latticePeriod,Matrix.cons_val] at h0 h1 h2
  refine ContinuousLinearMap.ext fun x => ?_
  have e : x=(x.1/(2*π)) • ((2*π:ℝ),(0:ℝ),(0:ℝ))+(x.2.1/(2*π)) • ((0:ℝ),(2*π:ℝ),(0:ℝ))+
      (x.2.2/(2*π)) • ((0:ℝ),(0:ℝ),(2*π:ℝ)) := by
    ext <;> simp
  rw [e,map_add,map_add,map_smul,map_smul,map_smul,h0,h1,h2]; simp

/-- **Paper: `f^♯=cΩ+d`** for a continuous representative differentiable in
every chart and satisfying the four-leg identity on the regular surface. -/
theorem affine_of_null (p : 0<ν) {G : SlabWave → ℝ} (hGc : Continuous G)
    (hGd : ∀ a,DifferentiableAt ℝ (fun t => G (a+torusAngles t)) 0)
    (hae : ∀ᵐ w ∂(regularResonance ν p : Measure FreeWaves),legDefect G w=0) :
    ∃ c d : ℝ,∀ w,G w=c*legFreq ν w+d := by
  obtain ⟨a,b,c,hind⟩ := velocity_triangle (ν:=ν) p
  obtain ⟨c0,hc0⟩ := triangle_gradient (G:=liftDeriv G) (V:=legVel ν)
    (fun x y h => exchange_gradient p hGc hGd hae h) hind
  set L := liftDeriv G a-c0 • legVel ν a
  have dF := lift_hasFDeriv hGd
  have dΩ := lift_hasFDeriv (legFreq_lift (ν:=ν) p)
  have hd : ∀ y,fderiv ℝ (fun x => G (torusAngles x)) y=
      c0 • fderiv ℝ (fun x => legFreq ν (torusAngles x)) y+L := by
    intro y
    rw [(dF y).fderiv,(dΩ y).fderiv,liftDeriv_freq,←hc0 (torusAngles y)]; abel
  obtain ⟨-,d,hFd⟩ := periodic_gradient (fun y => (dF y).differentiableAt)
    (fun y => (dΩ y).differentiableAt) hd latticePeriod
    (fun y j => by simp only [torusAngles_period]) (fun y j => by simp only [torusAngles_period])
    period_span
  refine ⟨c0,d,fun w => ?_⟩
  obtain ⟨y,rfl⟩ : ∃ y,torusAngles y=w := by
    obtain ⟨x1,x2,x3⟩ := w
    induction x1 using QuotientAddGroup.induction_on
    induction x2 using QuotientAddGroup.induction_on
    induction x3 using QuotientAddGroup.induction_on
    exact ⟨(_,_,_),rfl⟩
  exact hFd y

/-- **The null space of the identity is affine in the frequency.** -/
theorem null_affine (p : 0<ν) {F : SlabWave → ℝ} (hF : Integrable F waveLaw)
    (hFm : StronglyMeasurable F)
    (hnull : ∀ᵐ w ∂(regularResonance ν p : Measure FreeWaves),legDefect F w=0) :
    ∃ c d : ℝ,F =ᵐ[waveLaw] fun w => c*legFreq ν w+d := by
  obtain ⟨G,hGc,hGd,hFG⟩ := global_rep p hF hFm hnull
  obtain ⟨c,d,h⟩ := affine_of_null p hGc hGd (defect_ae_of_eq p hFG hnull)
  exact ⟨c,d,hFG.trans (Eventually.of_forall fun w => h w)⟩

end
end SlabHeat3D
