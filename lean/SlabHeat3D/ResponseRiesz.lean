import SlabHeat3D.ResponseVector
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal Matrix SchwartzMap InnerProductSpace ComplexConjugate Interval ContDiff
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000

local notation "H" => Lp ℂ 2 (cellLaw.prod waveLaw)

local notation "D" => InnerProductSpace.toDual ℂ (Lp ℂ 2 (cellLaw.prod waveLaw))

/-- Real-linear form of bilinear Riesz representation, so time
differentiation commutes with the conversion of the dual vector. -/
def responseRiesz : (H →L[ℂ] ℂ) →L[ℝ] H :=
  let L : (H →L[ℂ] ℂ) →ₗ[ℝ] H := {
    toFun := fun f => star ((D).symm f)
    map_add' := by
      intro f g
      rw [map_add]
      generalize (D).symm f=a
      generalize (D).symm g=b
      apply Lp.ext
      filter_upwards [Lp.coeFn_star (a+b),Lp.coeFn_add a b,Lp.coeFn_star a,Lp.coeFn_star b,
        Lp.coeFn_add (star a) (star b)] with x i j k l m
      simp only [i,m,Pi.star_apply,Pi.add_apply,j,k,l,star_add]
    map_smul' := by
      intro r f
      change star ((D).symm (r • f))=r • star ((D).symm f)
      have h : (D).symm ((r:ℂ) • f)=conj (r:ℂ) • (D).symm f :=
        map_smulₛₗ (D).symm (r:ℂ) f
      rw [Complex.conj_ofReal,Complex.coe_smul] at h
      have t : ((r:ℂ) • f)=r • f := by
        apply ContinuousLinearMap.ext
        intro x
        exact Complex.coe_smul r (f x)
      rw [←t,h]
      generalize (D).symm f=a
      apply Lp.ext
      filter_upwards [Lp.coeFn_star (r • a),Lp.coeFn_smul r a,Lp.coeFn_star a,
        Lp.coeFn_smul r (star a)] with x i j k l
      simp only [i,l,Pi.star_apply,Pi.smul_apply,j,k,star_smul,star_trivial] }
  L.mkContinuous 1 (fun f => by
    have e (y : H) : ‖star y‖=‖y‖ := by
      rw [Lp.norm_def,Lp.norm_def]
      apply congrArg ENNReal.toReal
      apply eLpNorm_congr_norm_ae
      filter_upwards [Lp.coeFn_star y] with x h
      rw [h,Pi.star_apply,norm_star]
    change ‖star ((D).symm f)‖≤_
    rw [e,(D).symm.norm_map,one_mul])

theorem response_riesz_pair (l : H →L[ℂ] ℂ) (f : H) :
    (∫ x,f x*responseRiesz l x ∂cellLaw.prod waveLaw)=l f := by
  let y := (D).symm l
  have h : ⟪y,f⟫_ℂ=l f := InnerProductSpace.toDual_symm_apply
  rw [←h,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_star y] with x a
  rw [RCLike.inner_apply]
  exact congrArg (f x * ·) a

end
end SlabHeat3D
