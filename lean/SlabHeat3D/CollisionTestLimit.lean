import SlabHeat3D.CollisionLegApproximation
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000


/-- Pass a bounded test continuous away from the four grazing sets to
the actual regular measure. The same approximation controls both ends. -/
theorem collision_test_limit {ν : ℝ} (p : 0<ν) (f : FreeWaves → ℂ)
    {M : ℝ} (m : ∀ k,‖f k‖≤M)
    (c : ∀ k,(∀ i,collisionWaves k i ∉ collisionSeam) → ContinuousAt f k) :
    Tendsto (fun η => ∫ k,f k ∂resonanceMeasure ν η) (𝓝[>] 0)
      (𝓝 (∫ k,f k ∂(regularResonance ν p : Measure FreeWaves))) := by
  obtain ⟨σ,_,z,b,d⟩ := collision_leg_control p
  apply Metric.tendsto_nhds.mpr
  intro ε h
  obtain ⟨g,v,a⟩ := collision_leg_approximation z f m c (show 0<ε/3 by positivity)
  let G := BoundedContinuousFunction.mkOfCompact (⟨g,v⟩ : C(FreeWaves,ℂ))
  have t := (FiniteMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp
    (tendsto_regular_resonance p) G
  let ρ := (regularResonance ν p : Measure FreeWaves)
  have y := a ρ inferInstance d
  filter_upwards [self_mem_nhdsWithin,Metric.tendsto_nhds.mp t (ε/3) (by positivity)]
    with η hη l
  let μ := (finiteResonance ν p η : Measure FreeWaves)
  have x := a μ inferInstance (b η hη)
  change dist (∫ k,g k ∂μ) (∫ k,g k ∂ρ)<ε/3 at l
  change dist (∫ k,f k ∂μ) (∫ k,f k ∂ρ)<ε
  apply lt_of_le_of_lt (dist_triangle4 _ (∫ k,g k ∂μ) (∫ k,g k ∂ρ) _)
  rw [dist_comm (∫ k,g k ∂ρ) (∫ k,f k ∂ρ)]
  linarith

theorem collision_amplitude_bound {ν : ℝ} (p : 0<ν) :
    ∃ M : ℝ,0≤M ∧ ∀ ℓ l q X k,‖collisionAmplitude ν ℓ l q X k‖≤M := by
  obtain ⟨M,b⟩ := joint_amplitude_bound p
  refine ⟨|M|,abs_nonneg _,?_⟩
  intro ℓ l q X k
  rw [←aligned_amplitude]
  exact (b ℓ l q collisionSigns (X,invertThird k)).trans (le_abs_self _)

theorem collision_amplitude_cont_at {ν : ℝ} (p : 0<ν) (ℓ l q X : ℝ)
    (k : FreeWaves) (h : ∀ i,collisionWaves k i ∉ collisionSeam) :
    ContinuousAt (collisionAmplitude ν ℓ l q X) k := by
  have w (i : Fin 4) : Continuous (fun y => (bareFrequency ν (0,collisionWaves y i):ℂ)) :=
    Complex.continuous_ofReal.comp ((dispersion_cont ν).comp
      (continuous_const.prodMk (collision_leg_cont i)))
  have a (s : Bool) : ContinuousAt
      (collisionDifference ν (fun u => faceImpactSymbol ν ℓ l q (X,u) s)) k := by
    unfold collisionDifference
    apply tendsto_finset_sum
    intro i _
    have e := face_impact_cont_at p ℓ l q s (x := (X,collisionWaves k i)) (h i)
    exact (continuousAt_const.mul (w i).continuousAt).mul
      (e.comp (f := fun y => (X,collisionWaves y i))
        (continuous_const.prodMk (collision_leg_cont i)).continuousAt)
  have b : Continuous (fun y => ∏ i,(bareFrequency ν (0,collisionWaves y i):ℂ)^2) :=
    continuous_finset_prod _ fun i _ => (w i).pow 2
  apply (a true |>.mul (a false)).div b.continuousAt
  exact Finset.prod_ne_zero_iff.mpr fun i _ =>
    pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (bare_frequency_pos p _).ne')

end
end SlabHeat3D
