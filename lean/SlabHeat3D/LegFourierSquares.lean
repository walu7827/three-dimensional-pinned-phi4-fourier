import SlabHeat3D.ResonanceTimeLimit
import SlabHeat3D.LocalBessel
import SlabHeat3D.SpatialDensity
import SlabHeat3D.PolynomialBlocks
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000


def legCoeff (f : SlabWave → ℂ) (h : RelativeStep) :=
  ∫ k,f k*conj (stepWave h k) ∂waveLaw

theorem leg_square {f : SlabWave → ℂ} (c : Continuous f) {K : ℝ} (k : 0≤K)
    (b : ∀ x,‖f x‖≤K) (H : Finset RelativeStep) :
    √(∑ h ∈ H,‖legCoeff f h‖^2)≤K := by
  have p : MemLp f 2 waveLaw :=
    MemLp.of_bound c.aestronglyMeasurable K (Eventually.of_forall b)
  have a (h) : legCoeff f h=waveComponent (p.toLp _) h :=
    (component_local (X:=0) (f:=fun x => f x.2) p h).symm
  simp_rw [a]
  refine (component_square _ _).trans (le_of_sq_le_sq ?_ k)
  rw [wave_norm_square]
  have v := integral_mono_of_nonneg (μ:=waveLaw) (f:=fun x => ‖f x‖^2)
    (Eventually.of_forall fun x => sq_nonneg _) (integrable_const (K^2))
    (Eventually.of_forall fun x => pow_le_pow_left₀ (norm_nonneg _) (b x) 2)
  simpa using v

/-- Approximate the dependent leg, collecting equal frequencies before Bessel. -/
theorem leg_polynomial {r : SlabWave → ℂ} (c : Continuous r) {δ : ℝ} (d : 0<δ) :
    ∃ R : SlabWave → ℂ,Continuous R ∧ (∀ k,‖r k-R k‖≤δ) ∧
      ∃ H : Finset RelativeStep,∀ k,R k=∑ h ∈ H,legCoeff R h*stepWave h k := by
  obtain ⟨P,b⟩ := spatial_density (fun x _ _ => r x.2)
    (fun _ _ => c.comp continuous_snd) (fun _ => rfl) d
  obtain ⟨ι,fi,T,_,e⟩ := spatial_blocks (m:=fun n => n+1) P false false
  let R := fun k : SlabWave => ∑ i,rowSymbol (T i) (0,k)
  let H := Finset.univ.image (fun i => (T i).step)
  refine ⟨R,by unfold R rowSymbol rowValue stepWave; fun_prop,fun k => ?_,H,fun k => ?_⟩
  · have t := b (0,k) false false
    change ∀ x,slabSymbol P.terms x false false=∑ i,rowSymbol (T i) x at e
    rw [e] at t
    exact t
  · have a (h) : legCoeff R h=∑ i,if (T i).step=h then rowValue (T i) 0 else 0 :=
      local_finite_sum T 0 h
    simp only [a,sum_mul,ite_mul,zero_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    have m : (T i).step ∈ H := Finset.mem_image_of_mem (fun j => (T j).step) (Finset.mem_univ i)
    simp [sum_ite_eq,m,rowSymbol]

end
end SlabHeat3D
