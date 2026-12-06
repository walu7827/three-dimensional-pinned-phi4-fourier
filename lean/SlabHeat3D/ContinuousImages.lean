import SlabHeat3D.IntegratedImages
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

/-- Three normalized angle integrals. For physicalWave the normal phase
already has the positive length. The two transverse exponentials carry
the negative frequencies selected by the original face character. -/
def continuousImage (f : AngularField) (l m : ℤ) :=
  angleMean (-π) π (fun θ => planeCoeff (f θ) l m)

private theorem plane_sum {ι : Type*} (s : Finset ι) (g : ι → ℂ → ℂ → ℂ)
    (h : ∀ i,Continuous (fun z : ℝ × ℝ => g i z.1 z.2)) (l m : ℤ) :
    planeCoeff (fun x y => ∑ i ∈ s,g i x y) l m=∑ i ∈ s,planeCoeff (g i) l m := by
  let b := fun i y => modeCoeff (fun x => g i x y) l
  have bc (i : ι) : Continuous (fun y : ℝ => b i y) :=
    continuous_mode_coeff _ (f:=fun (y : ℝ) x => g i x y) ((h i).comp continuous_swap)
  have eq (y : ℝ) : modeCoeff (fun x => ∑ i ∈ s,g i x y) l=∑ i ∈ s,b i y :=
    mode_coeff_sum l s (fun i x => g i x y) (fun i => (h i).comp (continuous_id.prodMk continuous_const))
  unfold planeCoeff
  rw [←mode_coeff_sum m s b bc]
  change modeCoeff (fun y => modeCoeff (fun x => ∑ i ∈ s,g i x y) l) m=modeCoeff (fun y => ∑ i ∈ s,b i y) m
  apply congrArg (fun v : ℂ => ((2:ℂ)*π)⁻¹*v)
  apply intervalIntegral.integral_congr
  intro y _
  exact congrArg (fun v => Complex.exp (-(m:ℂ)*y*I)*v) (eq y)

theorem finite_continuous_images {ι : Type*} {M : ℕ} [NeZero M] (x : Face M) (H : ℕ)
    (s : Finset ι) (f : ι → AngularField)
    (h : ∀ i,Continuous (fun z : ℝ × ℝ × ℝ => f i z.1 z.2.1 z.2.2)) :
    imageReading x H (fun θ u v => ∑ b ∈ s,f b θ u v)=
      ∑ j ∈ nearImages H,∑ i ∈ nearImages H,∑ b ∈ s,
        continuousImage (f b) (imageIndex x.1 i) (imageIndex x.2 j) := by
  let a := fun j i b θ => planeCoeff (f b θ) (imageIndex x.1 i) (imageIndex x.2 j)
  have ac (j i : ℤ) (b : ι) : Continuous (a j i b) := continuous_plane_coeff (h b) _ _
  have e (θ : ℝ) (l m : ℤ) : planeCoeff (fun u v => ∑ b ∈ s,f b θ u v) l m=
      ∑ b ∈ s,planeCoeff (f b θ) l m :=
    plane_sum s (fun b => f b θ) (fun b => (h b).comp (continuous_const.prodMk continuous_id)) l m
  unfold imageReading imageBox continuousImage
  simp_rw [e]
  let d := fun j i θ => ∑ b ∈ s,a j i b θ
  have dc (j i : ℤ) : Continuous (d j i) := continuous_finset_sum _ (fun b _ => ac j i b)
  rw [angle_mean_sum _ _ (nearImages H) (fun j θ => ∑ i ∈ nearImages H,d j i θ)
    (fun j => continuous_finset_sum _ (fun i _ => dc j i))]
  apply sum_congr rfl; intro j _
  rw [angle_mean_sum _ _ _ (d j) (dc j)]
  exact sum_congr rfl (fun i _ => angle_mean_sum _ _ s (a j i) (ac j i))

end
end SlabHeat3D
