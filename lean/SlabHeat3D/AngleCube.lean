import SlabHeat3D.AngleIntegral
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion

open Set

def angleCube : Set RealTriple := Icc (-π) π ×ˢ Icc 0 (2*π) ×ˢ Icc 0 (2*π)

def openAngles : Set RealTriple := Ioo (-π) π ×ˢ Ioo 0 (2*π) ×ˢ Ioo 0 (2*π)

def angleFactor : ℂ := (((2:ℂ)*π)⁻¹)^3

theorem angle_cube_compact : IsCompact angleCube :=
  isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)

theorem open_angles_subset : openAngles ⊆ angleCube :=
  Set.prod_mono Ioo_subset_Icc_self (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)

theorem corner_interior {y : RealTriple} (hy : y ∈ angleCube) (c : Corner y) :
    y ∈ openAngles := by
  have aux {a b x : ℝ} (hx : x ∈ Icc a b) (h : Real.cos x=0)
      (l : Real.cos a≠0) (r : Real.cos b≠0) : x ∈ Ioo a b :=
    ⟨lt_of_le_of_ne hx.1 (fun e => l (e.symm ▸ h)),lt_of_le_of_ne hx.2 (fun e => r (e ▸ h))⟩
  exact ⟨aux hy.1 c.1 (by simp) (by simp),
    aux hy.2.1 c.2.1 (by simp) (by simp),aux hy.2.2 c.2.2 (by simp) (by simp)⟩

theorem cube_fubini {f : RealTriple → ℂ} (hf : Continuous f) :
    (∫ z in angleCube, f z)=
      ∫ t in Icc (-π) π, ∫ y in Icc 0 (2*π), ∫ x in Icc 0 (2*π), f (t,x,y) := by
  let S := Icc (0:ℝ) (2*π)
  let D := Icc (-π) π
  have i : Integrable f ((volume.restrict D).prod (volume.restrict (S ×ˢ S))) := by
    rw [Measure.prod_restrict]
    exact hf.continuousOn.integrableOn_compact angle_cube_compact
  change (∫ z, f z ∂((volume : Measure ℝ).prod volume).restrict (D ×ˢ S ×ˢ S))=_
  rw [←Measure.prod_restrict,integral_prod _ i]
  congr 1
  funext t
  have c : Continuous (fun p : Direction => f (t,p)) := hf.comp (continuous_const.prodMk continuous_id)
  have j : Integrable (fun p => f (t,p)) ((volume.restrict S).prod (volume.restrict S)) := by
    rw [Measure.prod_restrict]
    exact c.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  change (∫ p, f (t,p) ∂((volume : Measure ℝ).prod volume).restrict (S ×ˢ S))=_
  rw [←Measure.prod_restrict,integral_prod_symm _ j]

theorem triple_cube {f : RealTriple → ℂ} (hf : Continuous f) :
    tripleAverage f=angleFactor*(∫ z in angleCube, f z) := by
  rw [cube_fubini hf]
  have a : -π≤π := by linarith [Real.pi_pos]
  have b : (0:ℝ)≤2*π := by positivity
  simp only [tripleAverage,angleMean,intervalIntegral.integral_of_le a,
    intervalIntegral.integral_of_le b,integral_Icc_eq_integral_Ioc,integral_const_mul,angleFactor]
  ring

theorem angle_wave_cont {a : AngularPoint → ℂ} (ha : Continuous a) (u : Control) (t : ℝ) :
    Continuous (angleWave u t a) := by
  unfold angleWave carrier phase wave latticeEnergy dot3
  fun_prop

theorem supported_average {a : AngularPoint → ℂ} (ha : Continuous a)
    (sub : ∀ p ∈ tsupport a, p.2 ∈ openAngles) (u : Control) (t : ℝ) :
    tripleAverage (angleWave u t a)=angleFactor*(∫ y, angleWave u t a y) := by
  rw [triple_cube (angle_wave_cont ha u t)]
  congr 1
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro y hy
  have k : (u,y) ∉ tsupport a := fun h => hy (open_angles_subset (sub _ h))
  simp [angleWave,image_eq_zero_of_notMem_tsupport k]

end Dispersion

end
end SlabHeat3D
