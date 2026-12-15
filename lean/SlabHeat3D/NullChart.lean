import SlabHeat3D.RegularCollisionChart

/-! # M3, pr:gap null space: smoothness of the regular charts

Paper (proof of Proposition pr:gap): "On a small patch each projection
… Multiply the identity by a smooth nonnegative cutoff there …" and
"Differentiate along the exchange surface". Both steps use that the local
graph parametrization of the resonance surface is smooth. The chart map
`x ↦ (Φ(x),x₂)` has an invertible derivative wherever `∂₁Φ≠0`, so its
inverse is smooth on the target.
-/

namespace SlabHeat3D
open MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Topology

theorem triangular_bij (L : CollisionBox →L[ℝ] ℝ) (n : L (1,0)≠0) :
    Function.Bijective (fun x => (L x,x.2)) := by
  have e (a : ℝ) (z : CollisionBase) : L (a,z)=a*L (1,0)+L (0,z) := by
    rw [show (a,z)=a • ((1,0):CollisionBox)+(0,z) by simp [Prod.mk_add_mk],
      map_add,map_smul,smul_eq_mul]
  constructor
  · rintro ⟨a,z⟩ ⟨b,w⟩ h
    change (L (a,z),z)=(L (b,w),w) at h
    obtain ⟨q,rfl⟩ := Prod.mk.inj h
    rw [e a z,e b z] at q
    rw [mul_right_cancel₀ n (add_right_cancel q)]
  · rintro ⟨b,z⟩
    exact ⟨((b-L (0,z))/L (1,0),z),Prod.ext
      (show L ((b-L (0,z))/L (1,0),z)=b by rw [e,div_mul_cancel₀ _ n]; ring) rfl⟩

/-- The derivative of `x ↦ (φ x,x₂)` as a linear equivalence. -/
def triEquiv (L : CollisionBox →L[ℝ] ℝ) (n : L (1,0)≠0) : CollisionBox ≃L[ℝ] CollisionBox :=
  (LinearEquiv.ofBijective (L.prod (ContinuousLinearMap.snd ℝ ℝ CollisionBase)).toLinearMap
    (triangular_bij L n)).toContinuousLinearEquiv

theorem triEquiv_coe (L : CollisionBox →L[ℝ] ℝ) (n : L (1,0)≠0) :
    (triEquiv L n : CollisionBox →L[ℝ] CollisionBox)=L.prod (ContinuousLinearMap.snd ℝ ℝ CollisionBase) := by
  exact ContinuousLinearMap.coe_injective rfl

/-- **The inverse chart is smooth on its target.** -/
theorem chart_symm_smooth {ν : ℝ} (p : 0<ν) {k : FreeWaves} (C : RegularCollisionChart ν k)
    {y : CollisionBox} (hy : y ∈ C.e.target) : ContDiffAt ℝ ⊤ C.e.symm y := by
  have c := graphPhase_smooth p k C.E
  have hs : C.e.symm y ∈ C.e.source := C.e.map_target hy
  have n := C.regular _ hs
  have hfe : (⇑C.e)=fun x => (graphPhase ν k C.E x,x.2) := funext C.eq
  refine C.e.contDiffAt_symm (f₀':=triEquiv (fderiv ℝ (graphPhase ν k C.E) (C.e.symm y)) n) hy ?_ ?_
  · rw [triEquiv_coe,hfe]
    exact ((c.differentiable (by simp)) _).hasFDerivAt.prodMk hasFDerivAt_snd
  · rw [hfe]
    exact (c.contDiffAt.prodMk contDiffAt_snd)

end
end SlabHeat3D
