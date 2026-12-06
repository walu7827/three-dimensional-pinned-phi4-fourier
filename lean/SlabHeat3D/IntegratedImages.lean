import SlabHeat3D.TransverseImages
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

abbrev AngularField := ℝ → ℂ → ℂ → ℂ

structure BoxData (r K : ℝ) (f : AngularField) : Prop where
  cont : Continuous (fun z : ℝ × ℝ × ℝ => f z.1 z.2.1 z.2.2)
  left : ∀ θ (y : ℝ),StripData r K (fun x => f θ x y)
  right : ∀ θ (x : ℝ),StripData r K (f θ x)

theorem box_data_sum {ι : Type*} (s : Finset ι) (f : ι → AngularField) {r : ℝ} {K : ι → ℝ}
    (h : ∀ i,BoxData r (K i) (f i)) :
    BoxData r (∑ i ∈ s,K i) (fun θ x y => ∑ i ∈ s,f i θ x y) := by
  have sum (g : ι → ℂ → ℂ) (hg : ∀ i,StripData r (K i) (g i)) :
      StripData r (∑ i ∈ s,K i) (fun z => ∑ i ∈ s,g i z) :=
    ⟨fun z => sum_congr rfl (fun i _ => (hg i).periodic z),
      fun z hz => DifferentiableAt.fun_sum (fun i _ => (hg i).diff z hz),
      fun z hz => (norm_sum_le _ _).trans (sum_le_sum (fun i _ => (hg i).bound z hz))⟩
  exact ⟨continuous_finset_sum _ (fun i _ => (h i).cont),
    fun θ y => sum _ (fun i => (h i).left θ y),fun θ x => sum _ (fun i => (h i).right θ x)⟩

theorem continuous_plane_coeff {f : AngularField}
    (h : Continuous (fun z : ℝ × ℝ × ℝ => f z.1 z.2.1 z.2.2)) (l m : ℤ) :
    Continuous (fun θ => planeCoeff (f θ) l m) := by
  apply continuous_mode_coeff m (f:=fun θ y => modeCoeff (fun x => f θ x y) l)
  apply continuous_mode_coeff l (f:=fun z : ℝ × ℝ => fun x => f z.1 x z.2)
  exact h.comp (show Continuous (fun z : (ℝ × ℝ) × ℝ => (z.1.1,z.2,z.1.2)) by fun_prop)

variable {M : ℕ} [NeZero M]

def gridReading (x : Face M) (f : AngularField) :=
  ((2*π:ℝ):ℂ)⁻¹*faceModeAverage x (fun k =>
    ∫ θ in -π..π,f θ (transverseFrequency k.1) (transverseFrequency k.2))

def imageReading (x : Face M) (H : ℕ) (f : AngularField) :=
  angleMean (-π) π (fun θ => imageBox x H (f θ))

theorem grid_reading_mean (x : Face M) (f : AngularField)
    (h : Continuous (fun z : ℝ × ℝ × ℝ => f z.1 z.2.1 z.2.2)) :
    gridReading x f=angleMean (-π) π (fun θ =>
      faceModeAverage x (fun k => f θ (transverseFrequency k.1) (transverseFrequency k.2))) := by
  have c (k : Face M) : Continuous (fun θ => faceCharacter k x*
      f θ (transverseFrequency k.1) (transverseFrequency k.2)) :=
    continuous_const.mul (h.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const)))
  simp only [gridReading,angleMean,faceModeAverage,Complex.ofReal_mul,Complex.ofReal_ofNat,
    intervalIntegral.integral_div,intervalIntegral.integral_finset_sum (fun k _ => (c k).intervalIntegrable ..),
    intervalIntegral.integral_const_mul]

theorem integrated_image_error {r K : ℝ} (rp : 0<r) (kp : 0≤K) (x : Face M) (H : ℕ)
    {f : AngularField} (hf : BoxData r K f) :
    ‖gridReading x f-imageReading x H f‖≤boxTail r K H M := by
  rw [grid_reading_mean x f hf.cont,imageReading]
  apply angle_mean_dist (by ring)
  · unfold faceModeAverage
    apply Continuous.div_const
    exact continuous_finset_sum _ (fun _ _ =>
      continuous_const.mul (hf.cont.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const))))
  · exact continuous_finset_sum _ (fun _ _ => continuous_finset_sum _ (fun _ _ =>
      continuous_plane_coeff hf.cont _ _))
  · intro θ
    exact transverse_image_error rp kp x H _ (hf.cont.comp (continuous_const.prodMk continuous_id))
      (hf.left θ) (hf.right θ)

end
end SlabHeat3D
