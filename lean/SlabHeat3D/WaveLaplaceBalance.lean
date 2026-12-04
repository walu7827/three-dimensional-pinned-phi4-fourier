import SlabHeat3D.LaplaceDampedTrace
namespace SlabHeat3D
open Matrix Complex Filter Set MeasureTheory
open scoped Matrix BigOperators Topology
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def wavePencil (K : Matrix ι ι ℂ) (γ : ι → ℂ) (z : ℂ) := K+diagonal (fun j => z*(z+γ j))

theorem wave_pencil_action (K : Matrix ι ι ℂ) (γ : ι → ℂ) (z : ℂ) (q : ι → ℂ) (j : ι) :
    (wavePencil K γ z *ᵥ q) j=(K *ᵥ q) j+z*(z+γ j)*q j := by
  simp only [wavePencil,add_mulVec,Pi.add_apply,mulVec_diagonal]

structure ComplexWaveColumn (K : Matrix ι ι ℂ) (γ : ι → ℂ) (q p : ℝ → ι → ℂ) : Prop where
  position (t : ℝ) (j : ι) : HasDerivAt (fun s => q s j) (p t j) t
  momentum (t : ℝ) (j : ι) : HasDerivAt (fun s => p s j) (-(K *ᵥ q t) j-γ j*p t j) t
  bounded : ∀ j,∃ B : ℝ, ∀ t,0≤t → ‖q t j‖≤B ∧ ‖p t j‖≤B

/-- At finite time retain the boundary term even for noncommuting damping. -/
theorem wave_finite_laplace_balance {K : Matrix ι ι ℂ} {γ : ι → ℂ} {q p : ℝ → ι → ℂ}
    (h : ComplexWaveColumn K γ q p) (z : ℂ) (S : ℝ) (j : ι) :
    (wavePencil K γ z *ᵥ fun k => ∫ t in (0:ℝ)..S,laplaceWeight z t*q t k) j=
      p 0 j+(z+γ j)*q 0 j-laplaceWeight z S*(p S j+(z+γ j)*q S j) := by
  let W := wavePencil K γ z
  let v := fun (s : ℝ) (k : ι) => ∫ t in (0:ℝ)..s,laplaceWeight z t*q t k
  let F := fun s => (W *ᵥ v s) j+laplaceWeight z s*(p s j+(z+γ j)*q s j)
  have derivative (s : ℝ) : HasDerivAt F 0 s := by
    have integrand (k : ι) : Continuous (fun t => laplaceWeight z t*q t k) :=
      continuous_iff_continuousAt.mpr (fun r => ((laplace_weight_derivative z r).mul (h.position r k)).continuousAt)
    have dv (k : ι) : HasDerivAt (fun r => v r k) (laplaceWeight z s*q s k) s :=
      intervalIntegral.integral_hasDerivAt_right ((integrand k).intervalIntegrable ..)
        (integrand k).aestronglyMeasurable.stronglyMeasurableAtFilter (integrand k).continuousAt
    have b := (HasDerivAt.fun_sum (u:=Finset.univ) (fun k _ => (dv k).const_mul (W j k))).add
      ((laplace_weight_derivative z s).mul ((h.momentum s j).add ((h.position s j).const_mul (z+γ j))))
    convert b using 1
    have eq : (∑ k,W j k*(laplaceWeight z s*q s k))=laplaceWeight z s*((W *ᵥ q s) j) := by
      change _=laplaceWeight z s*∑ k,W j k*q s k
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro _ _; ring
    rw [eq,wave_pencil_action]; simp only [Pi.add_apply]; ring
  have e := is_const_of_deriv_eq_zero (fun s => (derivative s).differentiableAt) (fun s => (derivative s).deriv) S 0
  have v0 : v 0=0 := by funext k; simp [v]
  change (W *ᵥ v S) j+_= (W *ᵥ v 0) j+_ at e
  rw [v0,mulVec_zero] at e
  simp only [Pi.zero_apply,zero_add,laplaceWeight,Complex.ofReal_zero,mul_zero,Complex.exp_zero,one_mul] at e
  change (W *ᵥ v S) j=_
  unfold laplaceWeight; linear_combination e

theorem wave_infinite_laplace_balance {K : Matrix ι ι ℂ} {γ : ι → ℂ} {q p : ℝ → ι → ℂ}
    (h : ComplexWaveColumn K γ q p) {z : ℂ} (hz : 0<z.re) (j : ι) :
    (wavePencil K γ z *ᵥ fun k => timeLaplace z (fun t => q t k)) j=p 0 j+(z+γ j)*q 0 j := by
  let W := wavePencil K γ z
  have conv (k : ι) := finite_laplace_tendsto hz
    (continuous_iff_continuousAt.mpr (fun t => (h.position t k).continuousAt))
    (fun t ht => ((h.bounded k).choose_spec t ht).1)
  have row := tendsto_finset_sum Finset.univ (fun k _ => (conv k).const_mul (W j k))
  obtain ⟨B,hB⟩ := h.bounded j
  have endTerm := laplace_weighted_tendsto (q:=fun t => p t j+(z+γ j)*q t j) hz (B:=B+‖z+γ j‖*B) (fun t ht => by
    apply (norm_add_le _ _).trans
    rw [norm_mul]; exact add_le_add (hB t ht).2 (mul_le_mul_of_nonneg_left (hB t ht).1 (norm_nonneg _)))
  have rhs := (tendsto_const_nhds (x:=p 0 j+(z+γ j)*q 0 j) (f:=atTop (α:=ℝ))).sub endTerm
  apply tendsto_nhds_unique row
  simp only [sub_zero] at rhs
  exact rhs.congr (fun S => (wave_finite_laplace_balance h z S j).symm)

end
end SlabHeat3D
