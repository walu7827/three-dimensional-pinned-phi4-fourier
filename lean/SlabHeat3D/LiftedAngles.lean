import SlabHeat3D.PeriodWindow
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion
open Set

def planeWindow (p : Direction) := periodWindow 0 p.1*periodWindow 0 p.2
def angleWindow3 (p : RealTriple) := planeWindow p.2*periodWindow (-π) p.1

theorem lift_smooth : ContDiff ℝ 3 angleWindow3 :=
  (((window_smooth 0).comp contDiff_snd.fst).mul
    ((window_smooth 0).comp contDiff_snd.snd)).mul ((window_smooth _).comp contDiff_fst)

theorem product_support {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → ℂ} {g : Y → ℂ} (hf : HasCompactSupport f) (hg : HasCompactSupport g) :
    HasCompactSupport (fun p : X × Y => g p.2*f p.1) := by
  apply (IsCompact.prod hf hg).of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ ((isClosed_tsupport f).prod (isClosed_tsupport g))
  intro p hp
  exact ⟨subset_tsupport _ (fun h => hp (by simp [h])),
    subset_tsupport _ (fun h => hp (by simp [h]))⟩

theorem plane_window_compact : HasCompactSupport planeWindow := by
  have eq : planeWindow=fun p : Direction => periodWindow 0 p.2*periodWindow 0 p.1 :=
    funext fun _ => mul_comm _ _
  rw [eq]
  exact product_support (window_compact _) (window_compact _)

theorem lift_compact : HasCompactSupport angleWindow3 :=
  product_support (window_compact _) plane_window_compact

theorem lift_fubini {f : RealTriple → ℂ} (c : Continuous f) :
    (∫ p, f p*angleWindow3 p)=
      ∫ z : ℝ, (∫ y : ℝ, (∫ x : ℝ, f (z,x,y)*periodWindow 0 x)*periodWindow 0 y)*periodWindow (-π) z := by
  have i := (c.mul lift_smooth.continuous).integrable_of_hasCompactSupport (μ := volume) lift_compact.mul_left
  erw [integral_prod _ i]
  congr 1
  funext z
  have d : Continuous (fun p : Direction => f (z,p)*planeWindow p) :=
    (c.comp (continuous_const.prodMk continuous_id)).mul
      (((window_smooth _).continuous.comp continuous_fst).mul
        ((window_smooth _).continuous.comp continuous_snd))
  have j := d.integrable_of_hasCompactSupport (μ := volume) plane_window_compact.mul_left
  change (∫ p : Direction, f (z,p)*angleWindow3 (z,p))=_
  simp only [angleWindow3,←mul_assoc,integral_mul_const]
  erw [integral_prod_symm _ j]
  simp only [planeWindow,←mul_assoc,integral_mul_const]

structure PeriodicAngles (f : RealTriple → ℂ) : Prop where
  normal : ∀ x y, Function.Periodic (fun z => f (z,x,y)) (2*π)
  first : ∀ z y, Function.Periodic (fun x => f (z,x,y)) (2*π)
  second : ∀ z x, Function.Periodic (fun y => f (z,x,y)) (2*π)

theorem lift_average {f : RealTriple → ℂ} (c : Continuous f) (p : PeriodicAngles f) :
    tripleAverage f=angleFactor*(∫ z, f z*angleWindow3 z) := by
  let A := fun z y => angleMean 0 (2*π) (fun x => f (z,x,y))
  let B := fun z => angleMean 0 (2*π) (A z)
  have ca : Continuous (Function.uncurry A) :=
    continuous_angle_mean _ _ (f := fun (q : ℝ × ℝ) x => f (q.1,x,q.2))
      (c.comp (show Continuous (fun q : (ℝ × ℝ) × ℝ => (q.1.1,q.2,q.1.2)) by fun_prop))
  have cb : Continuous B := continuous_angle_mean _ _ ca
  have pa (z) : Function.Periodic (A z) (2*π) := by
    intro y
    exact congrArg (angleMean _ _) (funext fun x => p.second z x y)
  have pb : Function.Periodic B (2*π) := by
    intro z
    exact congrArg (angleMean _ _) (funext fun y =>
      congrArg (angleMean _ _) (funext fun x => p.normal x y z))
  let N := ((2:ℂ)*π)⁻¹
  have a (z y) : A z y=N*(∫ x, f (z,x,y)*periodWindow 0 x) := by
    have q := periodic_line 0 (c.comp (show Continuous (fun x => (z,x,y)) by fun_prop)) (p.first z y)
    rw [zero_add] at q
    exact q
  have b (z) : B z=N*(N*(∫ y, (∫ x, f (z,x,y)*periodWindow 0 x)*periodWindow 0 y)) := by
    have q := periodic_line 0 (ca.comp (continuous_const.prodMk continuous_id)) (pa z)
    rw [zero_add] at q
    change B z=N*(∫ y, A z y*periodWindow 0 y) at q
    simp only [q,a,mul_assoc,integral_const_mul]
  have k := periodic_line (-π) cb pb
  rw [show -π+2*π=π by ring] at k
  change angleMean (-π) π B=_
  rw [k,lift_fubini c]
  simp only [b,mul_assoc,integral_const_mul,angleFactor,N]
  ring
end Dispersion

end
end SlabHeat3D
