import SlabHeat3D.Read192Spectrum
import SlabHeat3D.Read192Range
namespace SlabHeat3D.EulerSum
open Finset Set Matrix
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "Mat" => Matrix S S ℝ
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "K" => physicalHartree n M p zero_le_one a s

private theorem root_eq192 : U=cfc Real.sqrt K := by
  unfold hartreeEnergyRoot
  rw [CFC.sqrt_eq_real_sqrt _ (physical_Hartree_posDef p zero_le_one a s).posSemidef.nonneg,
    cfcₙ_eq_cfc (hf0:=Real.sqrt_zero)]

private theorem inv_eq192 : U⁻¹=cfc (fun x => (Real.sqrt x)⁻¹) K := by
  have h := (physical_Hartree_posDef (n:=n) (M:=M) p zero_le_one a s).isHermitian.isSelfAdjoint
  have nz : ∀ x ∈ spectrum ℝ K,Real.sqrt x≠0 :=
    fun _ hx => (Real.sqrt_pos_of_pos ((sq_pos_of_pos p).trans_le (spectrum192 p a s hx).1)).ne'
  rw [Matrix.nonsing_inv_eq_ringInverse,root_eq192,cfc_inv Real.sqrt K nz
    Real.continuous_sqrt.continuousOn h]

private theorem spectral_error192 (f : ℝ → ℝ) (hf : ContinuousOn f (spectrum ℝ K))
    {δ : ℝ} (hd : 0<δ) (b : ∀ x ∈ spectrum ℝ K,|f x|≤δ) : ‖cfc f K‖≤δ := by
  have H := (physical_Hartree_posDef (n:=n) (M:=M) p zero_le_one a s).isHermitian.isSelfAdjoint
  let A := cfc f K
  have ht : Aᵀ=A := by
    have h : IsSelfAdjoint A := by unfold A; cfc_tac
    simpa only [Matrix.star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial] using h.star_eq
  have h : A*A≤algebraMap ℝ Mat (δ^2) := by
    unfold A
    rw [←cfc_mul f f K hf hf]
    apply (cfc_le_algebraMap_iff _ _ K (hf.mul hf) H).mpr
    intro x hx
    rw [←sq]
    exact sq_le_sq.mpr ((b x hx).trans (le_abs_self _))
  rw [←Matrix.l2_opNorm_toEuclideanCLM]
  apply ContinuousLinearMap.opNorm_le_bound _ hd.le
  intro y
  have q := (Matrix.le_iff.mp h).dotProduct_mulVec_nonneg y.ofLp
  rw [star_trivial,sub_mulVec,dotProduct_sub,sub_nonneg,Algebra.algebraMap_eq_smul_one,
    smul_mulVec,one_mulVec,dotProduct_smul,←mulVec_mulVec,dotProduct_mulVec,←mulVec_transpose,ht] at q
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hd.le (norm_nonneg _))).mp
  rw [mul_pow,EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,ofLp_toEuclideanCLM]
  simp only [Real.norm_eq_abs,sq_abs]
  simp only [sq,dotProduct] at q ⊢
  exact q

private theorem approx192 (f : ℝ → ℝ) (hf : ContinuousOn f (Icc (ν^2) (forwardCost ν 1 ^ 2)))
    {δ : ℝ} (hd : 0<δ) :
    ∃ P : Polynomial ℝ,∀ (n M : ℕ) [NeZero M] {ε : ℝ} (a : 0≤ε) (s : 3*ε<ν^4),
      ‖cfc f (physicalHartree n M p zero_le_one a s)-
        Polynomial.aeval (physicalHartree n M p zero_le_one a s) P‖≤δ := by
  obtain ⟨P,h⟩ := exists_polynomial_near_of_continuousOn _ _ _ hf δ hd
  refine ⟨P,?_⟩
  intro n M _ ε a s
  have H := (physical_Hartree_posDef (n:=n) (M:=M) p zero_le_one a s).isHermitian.isSelfAdjoint
  have sub := spectrum192 (n:=n) (M:=M) p a s
  rw [←cfc_polynomial P _ H,←cfc_sub _ _ _ (hf.mono sub) P.continuous.continuousOn]
  refine spectral_error192 p a s _ ((hf.mono sub).sub P.continuous.continuousOn) hd fun x hx => ?_
  rw [abs_sub_comm]
  exact (h x (sub hx)).le

/-- R22 after (193). Choose the approximants before the plate dimensions
and the coupling. The error is in the Euclidean operator norm. -/
theorem roots192 {δ : ℝ} (hd : 0<δ) :
    ∃ P Q : Polynomial ℝ,∀ (n M : ℕ) [NeZero M] {ε : ℝ} (a : 0≤ε) (s : 3*ε<ν^4),
      let H := physicalHartree n M p zero_le_one a s
      let B := hartreeEnergyRoot n M p zero_le_one a s
      range192 P.natDegree (Polynomial.aeval H P) ∧
      range192 Q.natDegree (Polynomial.aeval H Q) ∧
      ‖B-Polynomial.aeval H P‖≤δ ∧ ‖B⁻¹-Polynomial.aeval H Q‖≤δ := by
  obtain ⟨P,hP⟩ := approx192 p Real.sqrt Real.continuous_sqrt.continuousOn hd
  obtain ⟨Q,hQ⟩ := approx192 p (fun x => (Real.sqrt x)⁻¹)
    (Real.continuous_sqrt.continuousOn.inv₀ fun _ hx =>
      (Real.sqrt_pos_of_pos ((sq_pos_of_pos p).trans_le hx.1)).ne') hd
  refine ⟨P,Q,?_⟩
  intro n M _ ε a s
  dsimp only
  refine ⟨polynomial_range192 p a s P,polynomial_range192 p a s Q,?_,?_⟩
  · rw [root_eq192]
    exact hP n M a s
  · rw [inv_eq192]
    exact hQ n M a s

/-- The zero-time position covariance is the inverse stiffness. -/
theorem green192 {δ : ℝ} (hd : 0<δ) :
    ∃ P : Polynomial ℝ,∀ (n M : ℕ) [NeZero M] {ε : ℝ} (a : 0≤ε) (s : 3*ε<ν^4),
      let H := physicalHartree n M p zero_le_one a s
      range192 P.natDegree (Polynomial.aeval H P) ∧ ‖H⁻¹-Polynomial.aeval H P‖≤δ := by
  obtain ⟨P,hP⟩ := approx192 p (fun x => x⁻¹)
    (continuousOn_id.inv₀ fun _ hx => ((sq_pos_of_pos p).trans_le hx.1).ne') hd
  refine ⟨P,?_⟩
  intro n M _ ε a s
  let H := physicalHartree n M p zero_le_one a s
  have h := (physical_Hartree_posDef (n:=n) (M:=M) p zero_le_one a s).isHermitian.isSelfAdjoint
  have nz : ∀ x ∈ spectrum ℝ H,x≠0 :=
    fun _ hx => ((sq_pos_of_pos p).trans_le (spectrum192 p a s hx).1).ne'
  refine ⟨polynomial_range192 p a s P,?_⟩
  have b := hP n M a s
  rw [cfc_inv (fun x => x) H nz continuousOn_id h,cfc_id' ℝ H h,
    ←Matrix.nonsing_inv_eq_ringInverse] at b
  exact b

end
end SlabHeat3D.EulerSum
