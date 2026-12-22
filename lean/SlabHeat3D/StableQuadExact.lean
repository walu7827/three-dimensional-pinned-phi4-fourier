import SlabHeat3D.StableExactChart
import SlabHeat3D.QuadForm
import SlabHeat3D.GibbsMomentumParts

/-! # M3, the proof of (stable): Lemma quad-form in exact energy coordinates

Paper (technical.tex): "change to energy coordinates of the exact stiffness
`H_ex=(E_μ qq^T)^{-1}`. Let `K_0` be the skew part in the Gaussian
coefficient form, `B_0` the face momentum derivative … The identity of
Lemma quad-form gives `n(-K_0+B_0^*B_0)u+nε²M_Gd=o(1)`."
Paper (Lemma quad-form): "For quadratic polynomials `u,v`,
`⟨u,Tv⟩=μ[∂_qu·∂_pv-∂_pu·∂_qv+∂u·∂v]`. The right side depends only on the
covariance of `μ`, so it equals the bilinear form of the Gaussian model with
stiffness `H` and the same face friction."

In the exact energy coordinates `y=(Rq,p)`, `R=√H_ex`, the Gibbs covariance
of `y` is the identity: `RΣR=1`, momenta are standard and uncorrelated with
positions. For the centred quadratics `O Y=y^TYy-μ[y^TYy]` with symmetric
coefficients the pairing is therefore
`⟨O Y,T O Y'⟩_μ=-2⟨Y,K_0Y'⟩+4⟨Y,Y'⟩_face` (`exact_quad_form`), where
`K_0Y=A^TY+YA` is the harmonic Liouvillian of `R` (`liouv`) and
`⟨Y,Y'⟩_face` pairs the face momentum rows (`faceFrob`).
-/

namespace SlabHeat3D.EulerSum
open MeasureTheory Matrix Finset
open scoped Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false

section mom
variable {n M : ℕ} [NeZero M]

theorem momentumD_coord (b : Site n M) (k : SlabCoord (Site n M)) (x : Phase n M) :
    momentumD b (phaseCoord k) x=if k=Sum.inr b then 1 else 0 := by
  unfold momentumD
  rw [ContinuousLinearMap.fderiv]
  exact phaseCoord_quadUnit k (Sum.inr b)

theorem gibbs_coord_momentum {ε : ℝ} (he : 0 ≤ ε) (b : Site n M) (k : SlabCoord (Site n M)) :
    (∫ x,x.2 b*phaseCoord k x ∂gibbs n M 1 1 ε)=if k=Sum.inr b then 1 else 0 := by
  have hf := (phaseCoord k).hasTemperateGrowth
  have hp : Function.HasTemperateGrowth (fun x : Phase n M => x.2 b*phaseCoord k x) :=
    (phaseCoord (Sum.inr b)).hasTemperateGrowth.mul hf
  have hd : Function.HasTemperateGrowth (momentumD b (phaseCoord k)) := by
    have : momentumD b (phaseCoord k)=fun _ => if k=Sum.inr b then (1:ℝ) else 0 :=
      funext (momentumD_coord b k)
    rw [this]; exact Function.HasTemperateGrowth.const _
  have e := gibbs_momentum_parts one_pos zero_le_one he b (phaseCoord k).contDiff
    (physical_temperate_integrable one_pos zero_le_one he hf).1
    (physical_temperate_integrable one_pos zero_le_one he hd).1
    (physical_temperate_integrable one_pos zero_le_one he hp).1
  rw [← e]
  simp only [momentumD_coord]
  letI := gibbs_probability (n:=n) (M:=M) one_pos zero_le_one he
  split_ifs <;> simp

/-- **The Gibbs second moments of the phase coordinates**: `Σ` on positions,
the identity on momenta, no mixed moments. -/
theorem gibbs_phase_moments {ε : ℝ} (he : 0 ≤ ε) :
    (fun j l : SlabCoord (Site n M) => ∫ x,phaseCoord j x*phaseCoord l x ∂gibbs n M 1 1 ε)=
      fromBlocks (gibbsCov n M 1 1 ε) 0 0 1 := by
  funext j l
  rcases j with j|j <;> rcases l with l|l
  · simp only [fromBlocks_apply₁₁,gibbsCov,positionMoment,pow_one]; rfl
  · have := gibbs_coord_momentum (n:=n) (M:=M) he l (Sum.inl j)
    simp only [reduceCtorEq,if_false] at this
    simp only [fromBlocks_apply₁₂,zero_apply]
    rw [← this]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => by simp [phaseCoord,mul_comm])
  · have := gibbs_coord_momentum (n:=n) (M:=M) he j (Sum.inl l)
    simp only [reduceCtorEq,if_false] at this
    simp only [fromBlocks_apply₂₁,zero_apply]
    rw [← this]; rfl
  · have := gibbs_coord_momentum (n:=n) (M:=M) he j (Sum.inr l)
    simp only [Sum.inr.injEq] at this
    simp only [fromBlocks_apply₂₂,one_apply]
    rw [show (if j=l then (1:ℝ) else 0)=if l=j then 1 else 0 from by simp [eq_comm],← this]; rfl

end mom

/-! ### The energy chart as a matrix -/

section chartmat
variable {n M : ℕ} [NeZero M]

/-- The energy chart on phase coordinates, `y=𝓡(q,p)` with `𝓡=diag(R,1)`. -/
def chartMat (R : Matrix (Site n M) (Site n M) ℝ) : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ :=
  fromBlocks R 0 0 1

/-- The phase vector `(q,p)`. -/
def phaseVec (x : Phase n M) : SlabCoord (Site n M) → ℝ := fun k => phaseCoord k x

theorem energyChart_mat (R : Matrix (Site n M) (Site n M) ℝ) (x : Phase n M) :
    energyChart R x=chartMat R *ᵥ phaseVec x := by
  funext a
  rcases a with i|i
  · simp [energyChart,chartMat,phaseVec,fromBlocks_mulVec,phaseCoord,Function.comp_def]
  · simp [energyChart,chartMat,phaseVec,fromBlocks_mulVec,phaseCoord,Function.comp_def]

omit [NeZero M] in
theorem quad_dot {K : Type*} [Fintype K] (C : Matrix K K ℝ) (w : K → ℝ) :
    (∑ a,∑ b,C a b*(w a*w b))=w ⬝ᵥ (C *ᵥ w) := by
  simp only [dotProduct,mulVec,Finset.mul_sum]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring

/-- A quadratic in the energy chart is the quadratic `xᵀ(𝓡ᵀY𝓡)x` in phase coordinates. -/
theorem energyQuadratic_phase (R : Matrix (Site n M) (Site n M) ℝ)
    (Y : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) (x : Phase n M) :
    energyQuadratic R Y x=phaseQuad ((chartMat R)ᵀ*Y*chartMat R) x := by
  unfold energyQuadratic phaseQuad
  rw [quad_dot,show (∑ i,∑ j,((chartMat R)ᵀ*Y*chartMat R) i j*(phaseCoord i x*phaseCoord j x))=
      phaseVec x ⬝ᵥ (((chartMat R)ᵀ*Y*chartMat R) *ᵥ phaseVec x) from quad_dot _ _,energyChart_mat,dotProduct_comm,
    dotProduct_mulVec,← mulVec_transpose,dotProduct_comm,mulVec_mulVec,mulVec_mulVec,
    Matrix.mul_assoc]

end chartmat

/-! ### The pairing -/

section form
variable {n M : ℕ} [NeZero M]

theorem positionD_sub_const (s : Site n M) (f : Phase n M → ℝ) (c : ℝ) (x : Phase n M) :
    positionD s (fun y => f y-c) x=positionD s f x := by
  unfold positionD; rw [fderiv_sub_const (𝕜:=ℝ) (f:=f) (x:=x) c]

theorem momentumD_sub_const (s : Site n M) (f : Phase n M → ℝ) (c : ℝ) (x : Phase n M) :
    momentumD s (fun y => f y-c) x=momentumD s f x := by
  unfold momentumD; rw [fderiv_sub_const (𝕜:=ℝ) (f:=f) (x:=x) c]

theorem exQuad_phase (ε : ℝ) (Y : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) :
    ∃ c : ℝ,exQuad ε Y=fun x =>
      phaseQuad ((chartMat (energyRoot n M ε))ᵀ*Y*chartMat (energyRoot n M ε)) x-c :=
  ⟨_,funext fun x => by rw [exQuad,centeredEnergyQuadratic,energyQuadratic_phase]⟩

/-- Lemma quad-form for the centred exact quadratics, as the moment form of the
phase coefficients `𝓡ᵀY𝓡` with the Gibbs second moments. -/
theorem exact_quad_moments {ε : ℝ} (he : 0 ≤ ε) (Y Y' : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) :
    (∫ x,exQuad ε Y x*(-generator 1 1 ε 0 (exQuad ε Y') x) ∂gibbs n M 1 1 ε)=
      quadMomentForm ((chartMat (energyRoot n M ε))ᵀ*Y*chartMat (energyRoot n M ε))
        ((chartMat (energyRoot n M ε))ᵀ*Y'*chartMat (energyRoot n M ε)) (fromBlocks (gibbsCov n M 1 1 ε) 0 0 1) := by
  obtain ⟨c,hc⟩ := exQuad_phase (n:=n) (M:=M) ε Y
  obtain ⟨c',hc'⟩ := exQuad_phase (n:=n) (M:=M) ε Y'
  have tq (Z : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) :
      Function.HasTemperateGrowth (exQuad (n:=n) (M:=M) ε Z) :=
    (centered_energy_quadratic_poly 1 1 ε _ Z).temperate
  rw [← gibbs_phase_moments he,← physical_quad_form_moments one_pos zero_le_one he,
    physical_quad_form one_pos zero_le_one he (tq Y) (tq Y'),
    physical_quad_form one_pos zero_le_one he (phaseQuad_temperate _) (phaseQuad_temperate _),hc,hc']
  simp only [positionD_sub_const,momentumD_sub_const]

omit [NeZero M] in
theorem pair_sum {K : Type*} [Fintype K] (P Q m : Matrix K K ℝ) (k k' : K) :
    (∑ j,∑ l,P k j*Q k' l*m j l)=(P*m*Qᵀ) k k' := by
  simp only [mul_apply,transpose_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun l _ => by ring

/-- The moment form for symmetric coefficients, in matrix form. -/
theorem quadMomentForm_symm {A B : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ} (hA : Aᵀ=A)
    (hB : Bᵀ=B) (m : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) :
    quadMomentForm A B m=4*(∑ s : Site n M,((A*m*B) (Sum.inl s) (Sum.inr s)-(A*m*B) (Sum.inr s) (Sum.inl s)))+
      4*(∑ a : Face M,((A*m*B) (Sum.inr (left a)) (Sum.inr (left a))+
        (A*m*B) (Sum.inr (right a)) (Sum.inr (right a)))) := by
  have g (P : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) (hP : Pᵀ=P) (k j) :
      quadGrad P k j=2*P k j := by
    have := congrFun (congrFun hP j) k; simp only [transpose_apply] at this
    simp only [quadGrad,this]; ring
  have e (k k' : SlabCoord (Site n M)) :
      (∑ j,∑ l,quadGrad A k j*quadGrad B k' l*m j l)=4*(A*m*B) k k' := by
    simp only [g A hA,g B hB]
    have := pair_sum A B m k k'
    rw [hB] at this
    rw [← this,Finset.mul_sum]
    exact sum_congr rfl fun j _ => by rw [Finset.mul_sum]; exact sum_congr rfl fun l _ => by ring
  unfold quadMomentForm
  simp only [sub_mul,Finset.sum_sub_distrib,e]
  simp only [Finset.mul_sum,mul_sub,mul_add,Finset.sum_add_distrib,Finset.sum_sub_distrib]

theorem chart_conj_blocks (R : Matrix (Site n M) (Site n M) ℝ)
    (X : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) :
    (chartMat R)ᵀ*X*chartMat R=
      fromBlocks (Rᵀ*X.toBlocks₁₁*R) (Rᵀ*X.toBlocks₁₂) (X.toBlocks₂₁*R) X.toBlocks₂₂ := by
  conv_lhs => rw [← fromBlocks_toBlocks X]
  simp [chartMat,fromBlocks_transpose,fromBlocks_multiply]

theorem chart_cov {ε : ℝ} (he : 0 ≤ ε) :
    chartMat (energyRoot n M ε)*fromBlocks (gibbsCov n M 1 1 ε) 0 0 1*(chartMat (energyRoot n M ε))ᵀ=1 := by
  simp [chartMat,fromBlocks_transpose,fromBlocks_multiply,energyRoot_symm,root_cov_root he]

/-- The face pairing of the momentum rows of two coefficients. -/
def faceFrob (Y Y' : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) : ℝ :=
  ∑ a : Face M,∑ c,(Y (Sum.inr (left a)) c*Y' (Sum.inr (left a)) c+Y (Sum.inr (right a)) c*Y' (Sum.inr (right a)) c)

theorem frob_liouv_trace {R : Matrix (Site n M) (Site n M) ℝ}
    {Y Y' : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ} (hY : Yᵀ=Y) (hY' : Y'ᵀ=Y') :
    frob Y (liouv R Y')=2*trace (Y*Y'*flowGen R) := by
  rw [frob_trace,hY,liouv,Matrix.mul_add,trace_add,two_mul]
  congr 1
  · rw [← trace_transpose,transpose_mul,transpose_mul,transpose_transpose,hY,hY',trace_mul_comm,Matrix.mul_assoc]
  · rw [Matrix.mul_assoc]

omit [NeZero M] in
theorem trace_blocks {ι : Type} [Fintype ι] (A B C D : Matrix ι ι ℝ) :
    trace (fromBlocks A B C D)=trace A+trace D := by
  simp only [trace,diag_apply,Fintype.sum_sum_type,fromBlocks_apply₁₁,fromBlocks_apply₂₂]

theorem trace_flowGen (R : Matrix (Site n M) (Site n M) ℝ) (X : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) :
    trace (X*flowGen R)=trace (X.toBlocks₂₁*R)-trace (X.toBlocks₁₂*R) := by
  conv_lhs => rw [← fromBlocks_toBlocks X]
  simp only [flowGen,fromBlocks_multiply,trace_blocks,Matrix.mul_zero,zero_add,add_zero,Matrix.mul_neg,trace_neg]
  ring

/-- **Lemma quad-form in exact energy coordinates.** For symmetric `Y,Y'`,
`⟨O Y,T O Y'⟩_μ=-2⟨Y,K_0Y'⟩+4⟨Y,Y'⟩_face` with `T=-L` the actual zero-bias
generator and `μ` the interacting Gibbs law. -/
theorem exact_quad_form {ε : ℝ} (he : 0 ≤ ε) {Y Y' : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ}
    (hY : Yᵀ=Y) (hY' : Y'ᵀ=Y') :
    (∫ x,exQuad ε Y x*(-generator 1 1 ε 0 (exQuad ε Y') x) ∂gibbs n M 1 1 ε)=
      -2*frob Y (liouv (energyRoot n M ε) Y')+4*faceFrob Y Y' := by
  have hC : ∃ C,C=chartMat (energyRoot n M ε) := ⟨_,rfl⟩
  obtain ⟨C,hC⟩ := hC
  have sym (Z : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) (hZ : Zᵀ=Z) : (Cᵀ*Z*C)ᵀ=Cᵀ*Z*C := by
    rw [transpose_mul,transpose_mul,transpose_transpose,hZ,Matrix.mul_assoc]
  have prod : (Cᵀ*Y*C)*fromBlocks (gibbsCov n M 1 1 ε) 0 0 1*(Cᵀ*Y'*C)=Cᵀ*(Y*Y')*C := by
    calc (Cᵀ*Y*C)*fromBlocks (gibbsCov n M 1 1 ε) 0 0 1*(Cᵀ*Y'*C)
        =Cᵀ*Y*(C*fromBlocks (gibbsCov n M 1 1 ε) 0 0 1*Cᵀ)*Y'*C := by simp only [Matrix.mul_assoc]
      _=Cᵀ*(Y*Y')*C := by rw [hC,chart_cov he,Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [exact_quad_moments he,← hC,quadMomentForm_symm (sym Y hY) (sym Y' hY'),prod,hC,chart_conj_blocks,
    frob_liouv_trace hY hY',trace_flowGen]
  simp only [fromBlocks_apply₁₂,fromBlocks_apply₂₁,fromBlocks_apply₂₂]
  have t1 : (∑ s,((energyRoot n M ε)ᵀ*(Y*Y').toBlocks₁₂) s s)=trace ((Y*Y').toBlocks₁₂*energyRoot n M ε) := by
    change trace _=_; rw [trace_mul_comm,energyRoot_symm]
  have t2 : (∑ s,((Y*Y').toBlocks₂₁*energyRoot n M ε) s s)=trace ((Y*Y').toBlocks₂₁*energyRoot n M ε) := rfl
  have f (s : Site n M) : (Y*Y').toBlocks₂₂ s s=∑ c,Y (Sum.inr s) c*Y' (Sum.inr s) c := by
    simp only [toBlocks₂₂,of_apply,mul_apply]
    refine sum_congr rfl fun c _ => ?_
    have := congrFun (congrFun hY' (Sum.inr s)) c
    simp only [transpose_apply] at this
    rw [this]
  rw [Finset.sum_sub_distrib,t1,t2]
  simp only [f,faceFrob,← Finset.sum_add_distrib]
  ring

end form

end
end SlabHeat3D.EulerSum
