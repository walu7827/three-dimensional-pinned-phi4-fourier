import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import SlabHeat3D.PhysicalParityReturn
namespace SlabHeat3D
open MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal Matrix SchwartzMap InnerProductSpace ComplexConjugate Interval ContDiff
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1600000
local notation "H" => Lp ℂ 2 (cellLaw.prod waveLaw)
variable {ν ℓ T B : ℝ}

/-- The two factors allowed just after R13 (118). The spatial polynomial
already includes the mirror and transverse projections. -/
structure FixedProduct (T : ℝ) where
  ψ : ℝ → ℂ
  smooth : ContDiff ℝ ∞ ψ
  inside : tsupport ψ ⊆ Ioo 0 T
  poly : ScalarPolynomialData

def FixedProduct.vector (a : FixedProduct T) :=
  parityProduct T a.smooth.continuous (parityPolynomial a.poly)

def fixedSum (l : List (FixedProduct T)) : ParityTimeSpace T :=
  (l.map FixedProduct.vector).sum

private def times (z : ℂ) (a : FixedProduct T) : FixedProduct T where
  ψ t := z*a.ψ t
  smooth := contDiff_const.mul a.smooth
  inside := (show tsupport ((fun _ : ℝ => z)*a.ψ) ⊆ tsupport a.ψ from
    tsupport_mul_subset_right).trans a.inside
  poly := a.poly

private theorem times_vector (z : ℂ) (a : FixedProduct T) :
    (times z a).vector=z • a.vector := by
  apply Lp.ext
  have h := (parity_polynomial_smooth a.poly).1
  filter_upwards [parity_product_ae T (times z a).smooth.continuous h,
    parity_product_ae T a.smooth.continuous h,Lp.coeFn_smul z a.vector] with t b c d
  rw [d,Pi.smul_apply]
  apply Subtype.ext
  change ((parityProduct T (times z a).smooth.continuous (parityPolynomial a.poly) t : slabParity) : H)=
    z • (parityProduct T a.smooth.continuous (parityPolynomial a.poly) t : H)
  rw [b,c]
  exact mul_smul z (a.ψ t) _

def fixedProducts (T : ℝ) : Submodule ℂ (ParityTimeSpace T) where
  carrier := range fixedSum
  zero_mem' := ⟨[],by simp [fixedSum]⟩
  add_mem' := by
    rintro _ _ ⟨l,rfl⟩ ⟨k,rfl⟩
    exact ⟨l++k,by simp [fixedSum]⟩
  smul_mem' := by
    rintro z _ ⟨l,rfl⟩
    refine ⟨l.map (times z),?_⟩
    induction l with
    | nil => simp [fixedSum]
    | cons a l ih =>
      unfold fixedSum at *
      simp only [List.map_cons,List.sum_cons,ih,times_vector,smul_add]

def polynomialVector (d : ScalarPolynomialData) : slabParity :=
  ⟨(response_test_mem (parityPolynomial d)).toLp _,
    slab_test_mem (parity_polynomial_smooth d).1⟩

theorem polynomial_vector_total (v : slabParity)
    (h : ∀ d, ⟪polynomialVector d,v⟫_ℂ=0) : v=0 := by
  obtain ⟨d,hd⟩ := slab_polynomial_approximation v v.property
  have e : ∀ j, ⟪((polynomialVector (d j)):H),(v:H)⟫_ℂ=0 := fun j => h (d j)
  have c : Tendsto (fun j => ⟪((polynomialVector (d j)):H),(v:H)⟫_ℂ) atTop
      (𝓝 ⟪(v:H),(v:H)⟫_ℂ) := hd.inner tendsto_const_nhds
  apply Subtype.ext
  exact inner_self_eq_zero.mp (tendsto_nhds_unique c (by simp only [e]; exact tendsto_const_nhds))

end
end SlabHeat3D
