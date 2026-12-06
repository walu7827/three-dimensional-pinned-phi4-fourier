import SlabHeat3D.WaveLaplaceBalance
namespace SlabHeat3D
open Matrix Complex
open scoped Matrix BigOperators
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- S4 (29) without assuming the pencil invertible. The transforms of all
actual Green columns construct its right inverse. -/
theorem wave_green_laplace_resolvent {K G : Matrix ι ι ℂ} {γ : ι → ℂ} {q p : ι → ℝ → ι → ℂ}
    (kg : K*G=1) (hq : ∀ i,ComplexWaveColumn K γ (q i) (p i))
    (initQ : ∀ i j,q i 0 j=G j i) (initP : ∀ i j,p i 0 j=0) {z : ℂ} (hz : 0<z.re) :
    IsUnit (wavePencil K γ z) ∧ ∀ i j,timeLaplace z (fun t => q i t j)=
      (K⁻¹ j i-(wavePencil K γ z)⁻¹ j i)/z := by
  let W := wavePencil K γ z
  let Q : Matrix ι ι ℂ := fun j i => timeLaplace z (fun t => q i t j)
  have balance (j i : ι) : (W*Q) j i=(z+γ j)*G j i := by
    simpa only [initQ,initP,zero_add] using wave_infinite_laplace_balance (hq i) hz j
  have prod (j i : ι) : (W*G) j i=(K*G) j i+z*(z+γ j)*G j i :=
    wave_pencil_action K γ z (G.col i) j
  have inv : W*(G-z • Q)=1 := by
    rw [Matrix.mul_sub,Matrix.mul_smul]
    ext j i
    simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,prod,balance,kg]; ring
  have u : IsUnit W := isUnit_iff_exists_inv.mpr ⟨_,inv⟩
  refine ⟨u,?_⟩; intro i j
  have h := congrArg (fun A : Matrix ι ι ℂ => A j i) (Matrix.inv_eq_right_inv inv)
  change W⁻¹ j i=G j i-z*Q j i at h
  have nz : z≠0 := by rintro rfl; simp at hz
  change Q j i=(K⁻¹ j i-W⁻¹ j i)/z
  rw [Matrix.inv_eq_right_inv kg,h]; apply (eq_div_iff nz).mpr; ring

end
end SlabHeat3D
