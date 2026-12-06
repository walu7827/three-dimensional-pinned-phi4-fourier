import SlabHeat3D.ScalarLatticeKernel
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open scoped ComplexConjugate

theorem angle_mean_swap {a b c d : ℝ} (ab : a≤b) (cd : c≤d) (f : ℝ → ℝ → ℂ)
    (hf : Continuous (Function.uncurry f)) :
    angleMean a b (fun x => angleMean c d (f x))=
      angleMean c d (fun y => angleMean a b (fun x => f x y)) := by
  have hi : Integrable (Function.uncurry f)
      ((volume.restrict (Set.Ioc a b)).prod (volume.restrict (Set.Ioc c d))) := by
    rw [Measure.prod_restrict]
    exact (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  simp only [angleMean,intervalIntegral.integral_const_mul]
  simp only [intervalIntegral.integral_of_le ab,
    intervalIntegral.integral_of_le cd,integral_integral_swap hi]

/-- Any one of the three coordinate estimates controls the whole average. -/
theorem triple_average_by_slice {f : RealTriple → ℂ} (hf : Continuous f) {D : ℝ}
    (small : (∀ θ y,‖angleMean 0 (2*π) (fun x => f (θ,x,y))‖≤D) ∨
      (∀ θ x,‖angleMean 0 (2*π) (fun y => f (θ,x,y))‖≤D) ∨
      (∀ x y,‖angleMean (-π) π (fun θ => f (θ,x,y))‖≤D)) :
    ‖tripleAverage f‖≤D := by
  have p : (0:ℝ)≤2*π := by positivity
  have q : -π≤π := by linarith only [Real.pi_pos]
  rcases small with h|h|h
  · exact angle_mean_bound (by ring) (fun θ => angle_mean_bound (by ring) (h θ))
  · apply angle_mean_bound (by ring)
    intro θ
    rw [angle_mean_swap p p (fun y x => f (θ,x,y))
      (hf.comp (show Continuous (fun z : ℝ × ℝ => (θ,z.2,z.1)) by fun_prop))]
    exact angle_mean_bound (by ring) (h θ)
  · let g := fun θ y => angleMean 0 (2*π) (fun x => f (θ,x,y))
    have gc : Continuous (Function.uncurry g) :=
      continuous_angle_mean _ _ (f:=fun (z : ℝ × ℝ) x => f (z.1,x,z.2))
        (hf.comp (show Continuous (fun z : (ℝ × ℝ) × ℝ => (z.1.1,z.2,z.1.2)) by fun_prop))
    unfold tripleAverage
    rw [angle_mean_swap q p g gc]
    apply angle_mean_bound (by ring)
    intro y
    unfold g
    rw [angle_mean_swap q p (fun θ x => f (θ,x,y))
      (hf.comp (show Continuous (fun z : ℝ × ℝ => (z.1,z.2,y)) by fun_prop))]
    exact angle_mean_bound (by ring) (fun x => h x y)

theorem angle_mean_conj (a b : ℝ) (f : ℝ → ℂ) :
    angleMean a b (fun x => conj (f x))=conj (angleMean a b f) := by
  simp only [angleMean,intervalIntegral,integral_conj,map_mul,map_inv₀,map_ofNat,
    Complex.conj_ofReal,map_sub]

theorem scalar_kernel_conj (m s t : ℝ) (k : FrequencyTriple) :
    scalarKernel m (-s) t (-k)=conj (scalarKernel m s t k) := by
  have e (n : ℤ) (x : ℝ) : harmonic (-n) x=conj (harmonic n x) := by
    rw [harmonic,harmonic,←Complex.exp_conj]; congr 1
    simp only [map_mul,map_intCast,Complex.conj_ofReal,Complex.conj_I,Int.cast_neg]; ring
  have g (z) : latticePhase m (-s) t z=conj (latticePhase m s t z) := by
    rw [latticePhase,latticePhase,←Complex.exp_conj]; congr 1
    simp only [map_mul,Complex.conj_ofReal,Complex.conj_I,neg_mul,Complex.ofReal_neg]; ring
  simp only [scalarKernel,tripleAverage,character3,Prod.fst_neg,Prod.snd_neg,e,g,←map_mul,angle_mean_conj]

end
end SlabHeat3D
