import SlabHeat3D.PositionPairVariance
import SlabHeat3D.KineticStorageVariance
namespace SlabHeat3D
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal ProbabilityTheory
noncomputable section

private theorem variance_of_copies {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {U : Ω → ℝ} (h : MemLp U 2 μ) :
    Var[U;μ]=2*∫ z : Ω × Ω,((U z.1-U z.2)/2)^2 ∂μ.prod μ := by
  have hU := h.integrable (by norm_num)
  have ha : Integrable (fun z : Ω × Ω => (U z.1)^2) (μ.prod μ) := h.integrable_sq.comp_fst μ
  have hb : Integrable (fun z : Ω × Ω => (U z.2)^2) (μ.prod μ) := h.integrable_sq.comp_snd μ
  have hc : Integrable (fun z : Ω × Ω => U z.1*U z.2) (μ.prod μ) := hU.mul_prod hU
  have eq (z : Ω × Ω) : ((U z.1-U z.2)/2)^2=((U z.1)^2+(U z.2)^2-2*(U z.1*U z.2))/4 := by ring
  have hab : Integrable (fun z : Ω × Ω => (U z.1)^2+(U z.2)^2) (μ.prod μ) := ha.add hb
  simp_rw [eq]
  rw [variance_eq_sub h,integral_div,integral_sub hab (hc.const_mul 2),integral_add ha hb,
      integral_const_mul,integral_prod_mul,integral_fun_fst (fun x => U x^2),integral_fun_snd (fun x => U x^2)]
  simp; ring

variable {n M : ℕ} [NeZero M] {ν g ε : ℝ}

def storageVarianceConstant (ν g : ℝ) :=
  1/8+2*((ν^2+3/(2*ν^2))/2)*(2*((8*ν^4+384*g^2)/ν^2+120/(ν^2)^3)/(ν^2)^2+1/(2*ν^2))

theorem storageVarianceConstant_nonneg (ν g : ℝ) : 0≤storageVarianceConstant ν g := by
  unfold storageVarianceConstant; positivity

/-- Volume-linear variance of the *original* signed plane storage,
including the independent kinetic part, with one constant for every
plane, both free ends and all transverse periods. -/
theorem physical_plane_storage_variance (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε) (hε1 : ε≤1) (j : Fin n) :
    Var[planeStorage (M:=M) ν g ε j;gibbs n M ν g ε]≤
      (Fintype.card (Site n M):ℝ)*storageVarianceConstant ν g := by
  let G := gibbs n M ν g ε
  let Q := slabPositions n M ν g ε
  let P := slabMomenta n M
  let V := layerPotential (M:=M) ν g ε (planeWeight j)
  let U := fun x : Phase n M => V x.1
  let K := planeKinetic (M:=M) j
  let K' := fun x : Phase n M => K x.2
  letI : IsProbabilityMeasure G := gibbs_probability hν hg hε
  letI : IsProbabilityMeasure Q := slabPositions_probability hν hg hε
  have hV : Continuous V := by unfold V layerPotential; fun_prop
  have hK : Continuous K := by unfold K planeKinetic; fun_prop
  have hG : G=Q.prod P := gibbs_position_momentum_product hν hg hε
  have hP : MeasurePreserving Prod.snd G P := by rw [hG]; exact measurePreserving_snd
  have hKL : MemLp K 2 P := by
    let X := fun i : Site n M => fun x : ℝ => (planeWeight j i.1/2)*x^2
    have h1 (i) : MemLp (X i) 2 (gaussianReal 0 1) := standard_gaussian_square_L2.const_mul _
    change MemLp (fun p : Field n M => ∑ i,X i (p i)) 2 (Measure.pi (fun _ : Site n M => gaussianReal 0 1))
    apply memLp_finset_sum Finset.univ; intro i _
    exact (h1 i).comp_measurePreserving (measurePreserving_eval (fun _ : Site n M => gaussianReal 0 1) i)
  have hk : MemLp K' 2 G := hKL.comp_measurePreserving hP
  have split (x : Phase n M) : planeStorage ν g ε j x=U x+K' x := by
    dsimp only [planeStorage,U,K',V,K,planeKinetic]; rw [add_comm]
    congr 1; apply Finset.sum_congr rfl; intro i _; ring
  have hu : MemLp U 2 G := by
    have he : U = planeStorage ν g ε j - K' := by funext x; change U x=planeStorage ν g ε j x-K' x; rw [split]; ring
    rw [he]; exact (planeStorage_gibbs_L2 hν hg hε j).sub hk
  have hind : IndepFun U K' G := by rw [hG]; exact indepFun_prod hV.measurable hK.measurable
  have hvK : Var[K';G]=(Fintype.card (Site n M):ℝ)/8 := (hP.variance_fun_comp hK.measurable.aemeasurable).trans (physical_plane_kinetic_variance j)
  have hboth : Var[planeStorage ν g ε j;G]=Var[U;G]+Var[K';G] := by rw [show planeStorage ν g ε j=(fun x => U x+K' x) from funext split]; exact hind.variance_fun_add hu hk
  rw [show gibbs n M ν g ε=G from rfl,hboth,hvK,variance_of_copies hu]
  have hp := physical_potential_pair_bound (M:=M) hν hg hε hε1 j
  let A := (ν^2+3/(2*ν^2))/2
  let B := 2*((8*ν^4+384*g^2)/ν^2+120/(ν^2)^3)/(ν^2)^2+1/(2*ν^2)
  let N : ℝ := Fintype.card (Site n M)
  change (∫ z : Phase n M × Phase n M,((U z.1-U z.2)/2)^2 ∂G.prod G) ≤ A*(N*B) at hp
  change _≤N*(1/8+2*A*B)
  linarith only [hp]

/-- Equilibrium fluctuation half of the actual measuring-plane storage
proposition, with the original area-time normalization and no remaining
analytic assumption. -/
theorem physical_uniform_plane_fluctuation (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε) (hε1 : ε≤1)
    (j : Fin n) {T : ℝ≥0} (hT : 0<T) :
    let X := fun z : PreparedSample n M => microPath ν g ε 0 z
    let P := preparedLaw n M ν g ε
    let Y := fun z => planeHeat g j T (X z)
    let Q := fun z => recordQ ν g ε T (X z)
    |Real.sqrt ((∫ z,Y z^2 ∂P)/(2*area M*(T:ℝ)))-Real.sqrt ((∫ z,Q z^2 ∂P)/(2*area M*(T:ℝ)))|≤
      Real.sqrt (2*storageVarianceConstant ν g*((n:ℝ)+1)/(T:ℝ)) := by
  let W := planeStorage (M:=M) ν g ε j
  let G := gibbs n M ν g ε
  let C := storageVarianceConstant ν g
  have hC : 0≤C := storageVarianceConstant_nonneg ν g
  have hV := physical_plane_storage_variance (M:=M) hν hg hε hε1 j
  have hM := (planeStorage_continuous ν g ε j (M:=M)).measurable
  have hVar : Var[W;G]=∫ x,(W x-∫ y,W y ∂G)^2 ∂G := variance_eq_integral hM.aemeasurable
  have h := normalized_plane_fluctuation (M:=M) hν hg hε j hT
  dsimp only
  apply h.trans
  change 2*Real.sqrt (∫ x,(W x-∫ y,W y ∂G)^2 ∂G)/Real.sqrt (2*area M*(T:ℝ))≤_
  rw [←hVar]
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hV) (by norm_num : (0:ℝ)≤2)) (Real.sqrt_nonneg _)).trans_eq
  have card : (Fintype.card (Site n M):ℝ)=((n:ℝ)+1)*area M := by
    simp [Site,Fintype.card_prod,area,pow_two]
  rw [card]
  let N : ℝ := (n:ℝ)+1
  have hA : 0<area M := by unfold area; have := NeZero.pos M; positivity
  have hN : 0≤N := by dsimp [N]; positivity
  have ht : (0:ℝ)<T := hT
  change 2*Real.sqrt (N*area M*C)/Real.sqrt (2*area M*(T:ℝ))=Real.sqrt (2*C*N/(T:ℝ))
  calc
    _=Real.sqrt (4*(N*area M*C)/(2*area M*(T:ℝ))) := by rw [Real.sqrt_div (by positivity),Real.sqrt_mul (by norm_num : (0:ℝ)≤4),show Real.sqrt (4:ℝ)=2 by rw [show (4:ℝ)=2^2 by norm_num,Real.sqrt_sq (by norm_num : (0:ℝ)≤2)]]
    _=_ := by congr 1; field_simp [hA.ne',ht.ne']; ring

end
end SlabHeat3D
