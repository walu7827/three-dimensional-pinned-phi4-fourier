import SlabHeat3D.ReplicaMidpoint
namespace SlabHeat3D
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal ENNReal
noncomputable section
variable {n M : ℕ} [NeZero M]

def positionPrefactor (n M : ℕ) [NeZero M] (ν g ε : ℝ) : ℝ :=
  ((Real.sqrt (2*Real.pi))⁻¹ ^ Fintype.card (Site n M)*partition n M ν g ε)⁻¹

def positionWeight (ν g ε : ℝ) (q : Field n M) := positionPrefactor n M ν g ε*Real.exp (-potential ν g ε q)

def slabPositions (n M : ℕ) [NeZero M] (ν g ε : ℝ) : Measure (Field n M) :=
  volume.withDensity fun q => ENNReal.ofReal (positionWeight ν g ε q)

def slabMomenta (n M : ℕ) [NeZero M] : Measure (Field n M) := Measure.pi fun _ => gaussianReal 0 1

instance slabMomenta_probability : IsProbabilityMeasure (slabMomenta n M) := by unfold slabMomenta; infer_instance
instance slabPositions_sfinite (ν g ε : ℝ) : SFinite (slabPositions n M ν g ε) := by unfold slabPositions; infer_instance

theorem positionPrefactor_pos {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε) :
    0<positionPrefactor n M ν g ε := by
  have h := partition_pos (n:=n) (M:=M) hν hg hε
  unfold positionPrefactor; positivity

theorem positionWeight_continuous (ν g ε : ℝ) : Continuous (positionWeight (n:=n) (M:=M) ν g ε) := by
  unfold positionWeight potential; fun_prop

private def pPDF (p : Field n M) := ∏ i, gaussianPDFReal 0 1 (p i)

private theorem momenta_density : slabMomenta n M=
    volume.withDensity (fun p => ENNReal.ofReal (pPDF p)) := by
  classical
  unfold slabMomenta
  apply Measure.pi_eq; intro T hT
  have hnn (p : Field n M) : 0≤pPDF p := Finset.prod_nonneg fun i _ => gaussianPDFReal_nonneg ..
  have hi : Integrable (pPDF (n:=n) (M:=M)) := Integrable.fintype_prod (μ:=fun _ => volume) fun _ => integrable_gaussianPDFReal 0 1
  rw [withDensity_apply _ (MeasurableSet.univ_pi hT),←ofReal_integral_eq_lintegral_ofReal hi.restrict (ae_of_all _ hnn)]
  change ENNReal.ofReal (∫ p,pPDF p ∂(Measure.pi (fun _ : Site n M => (volume : Measure ℝ))).restrict (univ.pi T))=_
  rw [Measure.restrict_pi_pi,show (∫ p,pPDF p ∂Measure.pi (fun i => (volume : Measure ℝ).restrict (T i)))=
    ∏ i,∫ x in T i,gaussianPDFReal 0 1 x from integral_fintype_prod_eq_prod _]
  rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg (gaussianPDFReal_nonneg _ _))]
  exact Finset.prod_congr rfl fun i _ => (gaussianReal_apply_eq_integral 0 one_ne_zero (T i)).symm

/-- Exact independence of all original Gibbs momenta and of the potential
configuration. The position density retains its true normalizing factor. -/
theorem gibbs_position_momentum_product {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε) :
    gibbs n M ν g ε=(slabPositions n M ν g ε).prod (slabMomenta n M) := by
  let c := (Real.sqrt (2*Real.pi))⁻¹^Fintype.card (Site n M)
  have hc : 0<c := by dsimp [c]; positivity
  have hZ := partition_pos (n:=n) (M:=M) hν hg hε
  have hpdf (p : Field n M) : pPDF p=c*Real.exp (-(∑ i,p i^2/2)) := by
    simp only [pPDF,c,gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,←Real.exp_sum,←Finset.sum_neg_distrib,neg_div]
  have hp : Measurable (fun p : Field n M => ENNReal.ofReal (pPDF p)) := by simp_rw [hpdf]; fun_prop
  rw [slabPositions,momenta_density,prod_withDensity (positionWeight_continuous ν g ε).measurable.ennreal_ofReal hp]
  unfold gibbs; congr 1
  funext z
  rw [←ENNReal.ofReal_mul (show 0≤positionWeight ν g ε z.1 from mul_nonneg (positionPrefactor_pos hν hg hε).le (Real.exp_pos _).le),hpdf]
  congr 1
  change Real.exp (-((∑ i,z.2 i^2/2)+potential ν g ε z.1))/partition n M ν g ε=
    (c*partition n M ν g ε)⁻¹*Real.exp (-potential ν g ε z.1)*(c*Real.exp (-(∑ i,z.2 i^2/2)))
  rw [neg_add,Real.exp_add]; field_simp [hc.ne',hZ.ne']

theorem slabPositions_probability {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε) :
    IsProbabilityMeasure (slabPositions n M ν g ε) := by
  letI := gibbs_probability (n:=n) (M:=M) hν hg hε
  have h : (gibbs n M ν g ε) Set.univ=1 := measure_univ
  rw [gibbs_position_momentum_product hν hg hε,←Set.univ_prod_univ,Measure.prod_prod,measure_univ (μ:=slabMomenta n M),mul_one] at h
  exact ⟨h⟩

/-- Forgetting the momenta gives the original normalized position law. -/
theorem original_position_projection {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε) :
    MeasurePreserving Prod.fst (gibbs n M ν g ε) (slabPositions n M ν g ε) := by
  rw [gibbs_position_momentum_product hν hg hε]
  exact measurePreserving_fst

end
end SlabHeat3D
