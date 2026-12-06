import SlabHeat3D.AmplitudePolynomials
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

/-- Same order, intervals and normalization as continuousImage. -/
def tripleAverage (f : RealTriple → ℂ) :=
  angleMean (-π) π (fun t =>
    angleMean 0 (2*π) (fun y => angleMean 0 (2*π) (fun x => f (t,x,y))))

private theorem inner_cont {f : RealTriple → ℂ} (hf : Continuous f) :
    Continuous (fun z : ℝ × ℝ => angleMean 0 (2*π) (fun x => f (z.1,x,z.2))) :=
  continuous_angle_mean _ _ (f:=fun (z : ℝ × ℝ) x => f (z.1,x,z.2))
    (hf.comp (show Continuous (fun z : (ℝ × ℝ) × ℝ => (z.1.1,z.2,z.1.2)) by fun_prop))

private theorem middle_cont {f : RealTriple → ℂ} (hf : Continuous f) :
    Continuous (fun t => angleMean 0 (2*π) (fun y =>
      angleMean 0 (2*π) (fun x => f (t,x,y)))) :=
  continuous_angle_mean _ _ (f:=fun t y => angleMean 0 (2*π) (fun x => f (t,x,y))) (inner_cont hf)

theorem triple_average_dist {f g : RealTriple → ℂ} (hf : Continuous f) (hg : Continuous g)
    {D : ℝ} (h : ∀ z,‖f z-g z‖≤D) : ‖tripleAverage f-tripleAverage g‖≤D := by
  apply angle_mean_dist (by ring) (middle_cont hf) (middle_cont hg)
  intro t
  apply angle_mean_dist (by ring)
  · exact (inner_cont hf).comp (continuous_const.prodMk continuous_id)
  · exact (inner_cont hg).comp (continuous_const.prodMk continuous_id)
  intro y
  apply angle_mean_dist (by ring)
  · exact hf.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const))
  · exact hg.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const))
  exact fun x => h (t,x,y)

theorem angle_mean_const_mul (a b : ℝ) (v : ℂ) (f : ℝ → ℂ) :
    angleMean a b (fun x => v*f x)=v*angleMean a b f := by
  rw [angleMean,angleMean,intervalIntegral.integral_const_mul]; ring

theorem triple_average_const_mul (v : ℂ) (f : RealTriple → ℂ) :
    tripleAverage (fun z => v*f z)=v*tripleAverage f := by
  simp only [tripleAverage,angle_mean_const_mul]

theorem triple_average_sum {ι : Type*} (S : Finset ι) (f : ι → RealTriple → ℂ)
    (hf : ∀ i,Continuous (f i)) :
    tripleAverage (fun z => ∑ i ∈ S,f i z)=∑ i ∈ S,tripleAverage (f i) := by
  have e (t y : ℝ) :
      angleMean 0 (2*π) (fun x => ∑ i ∈ S,f i (t,x,y))=
        ∑ i ∈ S,angleMean 0 (2*π) (fun x => f i (t,x,y)) :=
    angle_mean_sum _ _ S (fun i x => f i (t,x,y)) (fun i =>
      (hf i).comp (continuous_const.prodMk (continuous_id.prodMk continuous_const)))
  have g (t : ℝ) :
      angleMean 0 (2*π) (fun y => ∑ i ∈ S,angleMean 0 (2*π) (fun x => f i (t,x,y)))=
        ∑ i ∈ S,angleMean 0 (2*π) (fun y => angleMean 0 (2*π) (fun x => f i (t,x,y))) :=
    angle_mean_sum _ _ S _ (fun i => (inner_cont (hf i)).comp (continuous_const.prodMk continuous_id))
  simp_rw [tripleAverage,e,g]
  exact angle_mean_sum _ _ S _ (fun i => middle_cont (hf i))

theorem image_as_average (f : AngularField) (l m : ℤ) :
    continuousImage f l m=tripleAverage (fun z =>
      harmonic (-m) z.2.2*(harmonic (-l) z.2.1*f z.1 z.2.1 z.2.2)) := by
  simp only [tripleAverage,harmonic,Int.cast_neg,angle_mean_const_mul]
  rfl

end
end SlabHeat3D
