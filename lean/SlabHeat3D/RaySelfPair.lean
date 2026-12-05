import SlabHeat3D.RayShortInputs
import SlabHeat3D.ImpactReversal
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate Matrix
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

local notation "Sym" => PacketPoint → Matrix Bool Bool ℂ

/-- R9 §3, zero-displacement contraction of the momentum row of Q_f
with the position row in energy coordinates. The position row has
only the inverse-frequency component and is even. -/
def raySelfPair (ν : ℝ) (f : PacketPoint → ℂ) (x : PacketPoint) :=
  branchMatrix f x true false*(bareFrequency ν x:ℂ)⁻¹

theorem ray_self_reverse (ν : ℝ) (f : PacketPoint → ℂ) (x : PacketPoint) :
    raySelfPair ν f (reverseWave x)= -raySelfPair ν f x := by
  unfold raySelfPair
  rw [reverse_frequency]
  simp [branchMatrix,polarSymbol,energyPolar,branchAmplitude,reverseWave]
  ring

theorem ray_self_integral (ν : ℝ) (f : PacketPoint → ℂ) (X : ℝ) :
    (∫ k : SlabWave,raySelfPair ν f (X,k) ∂waveLaw)=0 := by
  let g := fun k : SlabWave => raySelfPair ν f (X,k)
  have e (k : SlabWave) : g (-k)= -g k := ray_self_reverse ν f (X,k)
  have h := reverse_wave_law.integral_comp (MeasurableEquiv.neg SlabWave).measurableEmbedding g
  change (∫ k,g (-k) ∂waveLaw)=∫ k,g k ∂waveLaw at h
  simp_rw [e,integral_neg] at h
  exact neg_eq_self.mp h

/-- The zero integral is an actual contraction for almost every X. -/
theorem ray_self_cancel {ν : ℝ} (hν : 0<ν) {a : ℕ → Sym} {f : PacketPoint → ℂ}
    (h : RayMatrixLimit 0 (fun n _ => a n) (fun _ => branchMatrix f)) :
    ∀ᵐ X ∂cellLaw,Integrable (fun k : SlabWave => raySelfPair ν f (X,k)) waveLaw ∧
      (∫ k : SlabWave,raySelfPair ν f (X,k) ∂waveLaw)=0 := by
  have w : Continuous (fun x : PacketPoint => (bareFrequency ν x:ℂ)⁻¹) :=
    (Complex.continuous_ofReal.comp (dispersion_cont ν)).inv₀ (fun x => by
      change (bareFrequency ν x:ℂ)≠0
      exact_mod_cast (bare_frequency_pos hν x).ne')
  have v := ray_short_mul (h true false)
    (ray_short_fixed 0 (f:=fun _ x => (bareFrequency ν x:ℂ)⁻¹) (w.comp continuous_snd))
  obtain ⟨C,_,b⟩ := v.bound
  filter_upwards [ray_cell_interior,Measure.ae_ae_of_ae_prod v.limit] with X hx l
  have z : (0:ℝ) ∈ Icc (0:ℝ) 0 := ⟨le_rfl,le_rfl⟩
  have c (n) := (v.cont n).comp ((continuous_const (y:=(0:ℝ))).prodMk
    ((continuous_const (y:=X)).prodMk (continuous_id (X:=SlabWave))))
  have u := l.mono fun _ p => p 0 z
  have m := aestronglyMeasurable_of_tendsto_ae atTop (fun n => (c n).aestronglyMeasurable) u
  refine ⟨(integrable_const C).mono' m ?_,ray_self_integral ν f X⟩
  filter_upwards [u] with k t
  exact le_of_tendsto' t.norm (fun n => b n 0 z (X,k) ⟨hx.1.le,hx.2.le⟩)

theorem ray_face_branch (ν ℓ η : ℝ) :
    (fun x => polarSymbol (faceImpactSymbol ν ℓ η ℓ x))=
      branchMatrix (fun x => faceImpactSymbol ν ℓ η ℓ x true) := by
  funext x
  unfold branchMatrix
  congr 1
  funext s
  cases s
  · exact (reverse_impact ν ℓ η ℓ x true).symm
  · rfl

end
end SlabHeat3D
