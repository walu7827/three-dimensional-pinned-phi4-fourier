import SlabHeat3D.LocalCoefficient
import Mathlib.Analysis.Fourier.AddCircleMulti

/-! # The Fourier basis of `L²(waveLaw)`

Paper (proof of Proposition pr:gap): "One supremum and two Parseval
estimates …", "its operator norm is bounded by the product of two Fourier
suprema". The characters `stepWave h`, `h ∈ ℤ³`, form a Hilbert basis of
`L²` on the three-torus `SlabWave`: orthonormality is `step_match`, density
is Stone–Weierstrass as in mathlib's `mFourierBasis`.
-/

namespace SlabHeat3D
open MeasureTheory Set Filter PacketTopology Submodule Algebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 200000
open scoped Real ComplexConjugate InnerProductSpace
local notation "H" => Lp ℂ 2 waveLaw

theorem stepWave_cont (h : RelativeStep) : Continuous (stepWave h) := by
  unfold stepWave
  exact ((fourier h.1).continuous.comp continuous_fst).mul
    (((fourier h.2.1).continuous.comp continuous_snd.fst).mul
      ((fourier h.2.2).continuous.comp continuous_snd.snd))

def stepC (h : RelativeStep) : C(SlabWave,ℂ) := ⟨stepWave h,stepWave_cont h⟩

theorem stepWave_add (a b : RelativeStep) (k : SlabWave) :
    stepWave (a+b) k=stepWave a k*stepWave b k := by
  simp only [stepWave,Prod.fst_add,Prod.snd_add,fourier_add]; ring

theorem stepWave_neg (a : RelativeStep) (k : SlabWave) :
    stepWave (-a) k=conj (stepWave a k) := by
  simp only [stepWave,Prod.fst_neg,Prod.snd_neg,fourier_neg,map_mul]

theorem stepWave_zero (k : SlabWave) : stepWave 0 k=1 := by
  simp [stepWave]

def stepSubalgebra : StarSubalgebra ℂ C(SlabWave,ℂ) where
  toSubalgebra := Algebra.adjoin ℂ (range stepC)
  star_mem' := by
    change Algebra.adjoin ℂ (range stepC) ≤ star (Algebra.adjoin ℂ (range stepC))
    refine adjoin_le ?_
    rintro _ ⟨n,rfl⟩
    refine subset_adjoin ⟨-n,?_⟩
    ext1 x
    simp only [stepC,ContinuousMap.coe_mk,stepWave_neg,ContinuousMap.star_apply]
    rfl

theorem stepSubalgebra_coe :
    stepSubalgebra.toSubalgebra.toSubmodule=span ℂ (range stepC) := by
  apply adjoin_eq_span_of_subset
  refine .trans (fun x => Submonoid.closure_induction (fun _ => id) ⟨0,?_⟩ ?_) subset_span
  · ext z; simp [stepC,stepWave_zero]
  · rintro _ _ _ _ ⟨m,rfl⟩ ⟨n,rfl⟩
    refine ⟨m+n,?_⟩
    ext z
    simp only [stepC,ContinuousMap.coe_mk,ContinuousMap.mul_apply,stepWave_add]

theorem fourier_one_inj {x y : WaveCircle} (h : fourier 1 x=fourier 1 y) : x=y := by
  rw [fourier_one,fourier_one] at h
  exact AddCircle.injective_toCircle (by positivity) (Subtype.coe_inj.1 h)

theorem stepSubalgebra_separatesPoints : stepSubalgebra.SeparatesPoints := by
  intro x y hxy
  have mem (h : RelativeStep) : (stepC h : C(SlabWave,ℂ)) ∈ stepSubalgebra :=
    subset_adjoin ⟨h,rfl⟩
  by_cases h1 : x.1=y.1
  · by_cases h2 : x.2.1=y.2.1
    · have h3 : x.2.2 ≠ y.2.2 := fun h3 => hxy (Prod.ext h1 (Prod.ext h2 h3))
      refine ⟨_,⟨stepC (0,0,1),mem _,rfl⟩,fun e => h3 (fourier_one_inj ?_)⟩
      simpa [stepC,stepWave] using e
    · refine ⟨_,⟨stepC (0,1,0),mem _,rfl⟩,fun e => h2 (fourier_one_inj ?_)⟩
      simpa [stepC,stepWave] using e
  · refine ⟨_,⟨stepC (1,0,0),mem _,rfl⟩,fun e => h1 (fourier_one_inj ?_)⟩
    simpa [stepC,stepWave] using e

theorem span_stepC_closure_eq_top : (span ℂ (range stepC)).topologicalClosure=⊤ := by
  rw [← stepSubalgebra_coe]
  exact congr_arg (fun s => s.toSubalgebra.toSubmodule)
    (ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _
      stepSubalgebra_separatesPoints)

/-- The characters as elements of `L²(waveLaw)`. -/
abbrev stepLp (h : RelativeStep) : H := ContinuousMap.toLp (E:=ℂ) 2 waveLaw ℂ (stepC h)

theorem span_stepLp_closure_eq_top : (span ℂ (range stepLp)).topologicalClosure=⊤ := by
  simpa only [map_span,ContinuousLinearMap.coe_coe,← range_comp,Function.comp_def] using
    (ContinuousMap.toLp_denseRange ℂ waveLaw ℂ (p:=2) (by simp)).topologicalClosure_map_submodule
      span_stepC_closure_eq_top

theorem orthonormal_stepLp : Orthonormal ℂ stepLp := by
  rw [orthonormal_iff_ite]
  intro a b
  rw [ContinuousMap.inner_toLp]
  have := step_match b a
  simp only [stepC,ContinuousMap.coe_mk]
  rw [this]
  exact if_congr eq_comm rfl rfl

/-- **The Fourier basis of `L²(waveLaw)`.** -/
def waveBasis : HilbertBasis RelativeStep ℂ H :=
  HilbertBasis.mk orthonormal_stepLp span_stepLp_closure_eq_top.ge

@[simp] theorem coe_waveBasis : ⇑waveBasis=stepLp := HilbertBasis.coe_mk _ _

theorem stepLp_ae (h : RelativeStep) : stepLp h =ᵐ[waveLaw] stepWave h :=
  ContinuousMap.coeFn_toLp waveLaw (stepC h)

/-- The basis coefficients are the Fourier coefficients `∫ f·conj(e_h)`. -/
theorem waveBasis_repr (f : H) (h : RelativeStep) :
    waveBasis.repr f h=∫ k,f k*conj (stepWave h k) ∂waveLaw := by
  rw [waveBasis.repr_apply_apply,L2.inner_def,coe_waveBasis]
  apply integral_congr_ae
  filter_upwards [stepLp_ae h] with k e
  rw [RCLike.inner_apply,e,mul_comm]

/-- **Parseval** for inner products. -/
theorem wave_parseval (f g : H) :
    HasSum (fun h => conj (waveBasis.repr f h)*waveBasis.repr g h) (⟪f,g⟫_ℂ) := by
  have := waveBasis.hasSum_inner_mul_inner f g
  simpa [waveBasis.repr_apply_apply,inner_conj_symm,mul_comm] using this

end
end SlabHeat3D
