import SlabHeat3D.GibbsProduct
namespace SlabHeat3D
open MeasureTheory ProbabilityTheory
open scoped BigOperators ProbabilityTheory NNReal
noncomputable section
variable {n M : ℕ} [NeZero M]

theorem standard_gaussian_square_L2 : MemLp (fun x : ℝ => x^2) 2 (gaussianReal 0 1) := by
  have h : MemLp id 4 (gaussianReal 0 1) := memLp_id_gaussianReal' _ (by norm_num)
  haveI : ENNReal.HolderTriple 4 4 2 := by
    constructor; apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp; norm_num [ENNReal.toReal_add]
  simpa [pow_two] using (h.mul h : MemLp (id*id) 2 (gaussianReal 0 1))

/-- The exact unit-temperature kinetic variance used in the slab:
the variance of squared standard normal momentum is two. -/
theorem standard_gaussian_square_variance :
    Var[(fun x : ℝ => x^2); gaussianReal 0 1]=2 := by
  let w := gaussianPDFReal 0 1
  let c := (Real.sqrt (2*Real.pi))⁻¹
  have hw (x : ℝ) : w x=c*Real.exp (-(1/2:ℝ)*x^2) := by
    dsimp [w,c,gaussianPDFReal]; congr 2 <;> ring_nf
  have hi (k : ℕ) : Integrable (fun x : ℝ => w x*x^k) := by
    have h := (integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0:ℝ)<1/2) (s:=(k:ℝ)) (by linarith only [Nat.cast_nonneg k (α:=ℝ)])).const_mul c
    simp only [Real.rpow_natCast] at h
    apply h.congr; apply ae_of_all; intro x; dsimp only; rw [hw]; ring
  have hd (x : ℝ) : HasDerivAt w (-(w x*x)) x := by
    rw [show w=fun y => c*Real.exp (-(1/2:ℝ)*y^2) from funext hw]
    convert ((((hasDerivAt_id x).pow 2).const_mul (-(1/2:ℝ))).exp.const_mul c) using 1; simp; ring
  have hp (x : ℝ) : HasDerivAt (fun y : ℝ => y^3) (3*x^2) x := by simpa using (hasDerivAt_id x).pow 3
  have h1 : Integrable (fun x : ℝ => fderiv ℝ w x 1*x^3) := by
    apply (hi 4).neg.congr; apply ae_of_all; intro x
    change -(w x*x^4)=fderiv ℝ w x 1*x^3; rw [fderiv_apply_one_eq_deriv,(hd x).deriv]; ring
  have h2 : Integrable (fun x : ℝ => w x*fderiv ℝ (fun y : ℝ => y^3) x 1) := by
    apply ((hi 2).const_mul 3).congr; apply ae_of_all; intro x
    change 3*(w x*x^2)=w x*fderiv ℝ (fun y : ℝ => y^3) x 1; rw [fderiv_apply_one_eq_deriv,(hp x).deriv]; ring
  have hb := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h1 h2 (hi 3) (fun x _ => (hd x).differentiableAt) (fun x _ => (hp x).differentiableAt)
  have hL (x) : w x*fderiv ℝ (fun y : ℝ => y^3) x 1=3*(w x*x^2) := by rw [fderiv_apply_one_eq_deriv,(hp x).deriv]; ring
  have hR (x) : fderiv ℝ w x 1*x^3= -(w x*x^4) := by rw [fderiv_apply_one_eq_deriv,(hd x).deriv]; ring
  simp_rw [hL,hR] at hb; rw [integral_const_mul,integral_neg,neg_neg] at hb
  have hG (k : ℕ) : (∫ x : ℝ,x^k ∂gaussianReal 0 1)=∫ x : ℝ,w x*x^k := by
    rw [integral_gaussianReal_eq_integral_smul (v:=(1:ℝ≥0)) one_ne_zero]; rfl
  have hM : (∫ x : ℝ,x^2 ∂gaussianReal 0 1)=1 :=
    (variance_of_integral_eq_zero (μ:=gaussianReal 0 1) (X:=id) measurable_id.aemeasurable (integral_id_gaussianReal (μ:=0) (v:=1))).symm.trans variance_id_gaussianReal
  rw [variance_eq_sub standard_gaussian_square_L2]
  change (∫ x : ℝ,(x^2)^2 ∂gaussianReal 0 1)-(∫ x : ℝ,x^2 ∂gaussianReal 0 1)^2=2
  simp_rw [←pow_mul]; rw [hM,show (2:ℕ)*2=4 by decide,hG 4,←hb,←hG 2,hM]; norm_num

def planeKinetic (j : Fin n) (p : Field n M) := ∑ i,(planeWeight j i.1/2)*p i^2

theorem physical_plane_kinetic_variance (j : Fin n) :
    Var[planeKinetic (M:=M) j;slabMomenta n M]=(Fintype.card (Site n M):ℝ)/8 := by
  let X := fun (i : Site n M) (y : ℝ) => (planeWeight j i.1/2)*y^2
  have hx (i) : MemLp (X i) 2 (gaussianReal 0 1) := standard_gaussian_square_L2.const_mul _
  have h := variance_sum_pi (μ:=fun _ : Site n M => gaussianReal 0 1) hx
  have he : planeKinetic (M:=M) j=∑ i,fun p : Field n M => X i (p i) := by ext p; simp [planeKinetic,X,Finset.sum_apply]
  rw [he]; change _=(Fintype.card (Site n M):ℝ)/8
  rw [show slabMomenta n M=Measure.pi (fun _ : Site n M => gaussianReal 0 1) from rfl,h]
  have hv (i : Site n M) : Var[X i;gaussianReal 0 1]=1/8 := by
    rw [show X i=fun x : ℝ => (planeWeight j i.1/2)*x^2 from rfl,variance_const_mul,standard_gaussian_square_variance]
    unfold planeWeight; split_ifs <;> norm_num
  simp only [hv,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]; ring

end
end SlabHeat3D
