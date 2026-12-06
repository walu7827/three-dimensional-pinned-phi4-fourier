import SlabHeat3D.EnergyQuarticTensor
import SlabHeat3D.GibbsDegreeParity

namespace SlabHeat3D
open MeasureTheory Function Matrix
open scoped BigOperators Matrix
noncomputable section
variable {n M : ℕ} [NeZero M]
local notation "Idx" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Ph" => Phase n M
local notation "Pol" => ParityPolynomial (Phase n M)

def energyChart (U : Matrix Idx Idx ℝ) (x : Ph) : J → ℝ := Sum.elim (U *ᵥ x.1) x.2

def energyQuadratic (U : Matrix Idx Idx ℝ) (C : Matrix J J ℝ) (x : Ph) :=
  ∑ a,∑ b,C a b*(energyChart U x a*energyChart U x b)

def centeredEnergyQuadratic (ν g ε : ℝ) (U : Matrix Idx Idx ℝ) (C : Matrix J J ℝ) (x : Ph) :=
  energyQuadratic U C x-∫ z,energyQuadratic U C z ∂gibbs n M ν g ε

def energyQuartic (U : Matrix Idx Idx ℝ) (F : FourSlots J → ℝ) (x : Ph) := fourEvaluation F (energyChart U x)

private theorem polySum {K : Type*} [Fintype K] {d : ℕ} {f : K → Ph → ℝ} (h : ∀ i,Pol d (f i)) :
    Pol d (fun x => ∑ i,f i x) := ParityPolynomial.finset_sum Finset.univ (fun i _ => h i)

theorem energy_chart_linear_poly (U : Matrix Idx Idx ℝ) (a : J) : Pol 1 (fun x => energyChart U x a) := by
  cases a with
  | inl i => exact polySum (fun j => (phase_position_polynomial j).scale (U i j))
  | inr i => exact phase_momentum_polynomial i

theorem energy_quadratic_poly (U : Matrix Idx Idx ℝ) (C : Matrix J J ℝ) : Pol 2 (energyQuadratic U C) :=
  polySum (fun a => polySum (fun b => ((energy_chart_linear_poly U a).mul (energy_chart_linear_poly U b)).scale (C a b)))

theorem centered_energy_quadratic_poly (ν g ε : ℝ) (U : Matrix Idx Idx ℝ) (C : Matrix J J ℝ) :
    Pol 2 (centeredEnergyQuadratic ν g ε U C) := (energy_quadratic_poly U C).sub ((ParityPolynomial.const _).pad)

theorem energy_quartic_poly (U : Matrix Idx Idx ℝ) (F : FourSlots J → ℝ) : Pol 4 (energyQuartic U F) :=
  polySum (fun t : FourSlots J => ((((energy_chart_linear_poly U t.1.1).mul (energy_chart_linear_poly U t.1.2)).mul
    (energy_chart_linear_poly U t.2.1)).mul (energy_chart_linear_poly U t.2.2)).scale (F t))

private theorem const_of_zero_poly {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {d : ℕ} {f : E → ℝ}
    (h : ParityPolynomial E d f) : d=0 → ∃ c : ℝ,f=fun _ => c := by
  induction h with
  | const c => exact fun _ => ⟨c,rfl⟩
  | zero => exact fun _ => ⟨0,rfl⟩
  | add _ _ h1 h2 => intro e; obtain ⟨a,rfl⟩ := h1 e; obtain ⟨b,rfl⟩ := h2 e; exact ⟨a+b,rfl⟩
  | scale c _ hf => intro e; obtain ⟨a,rfl⟩ := hf e; exact ⟨c*a,rfl⟩
  | pad _ _ => omega
  | factor _ _ _ => omega

theorem physical_energy_quadratic_grade {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε)
    (U : Matrix Idx Idx ℝ) (C : Matrix J J ℝ) :
    GibbsEvenGrade ν g ε 1 (centeredEnergyQuadratic ν g ε U C) := by
  letI := gibbs_probability (n:=n) (M:=M) hν hg hε
  refine ⟨centered_energy_quadratic_poly ..,?_⟩
  intro j hj q hq
  have ej : j=0 := by omega
  obtain ⟨c,rfl⟩ := const_of_zero_poly hq (by omega)
  simp only [centeredEnergyQuadratic,integral_mul_const]
  rw [integral_sub (physical_temperate_integrable hν hg hε (energy_quadratic_poly U C).temperate).1 (integrable_const _)]
  simp

theorem energy_position_read (U A : Matrix Idx Idx ℝ) (h : A*U=1) (i : Idx) (x : Ph) :
    energyPositionRow A i ⬝ᵥ energyChart U x=x.1 i := by
  simp only [dotProduct,Fintype.sum_sum_type,energyPositionRow,energyChart,Sum.elim_inl,Sum.elim_inr,
    zero_mul,Finset.sum_const_zero,add_zero]
  change (A *ᵥ U *ᵥ x.1) i=_; rw [mulVec_mulVec,h,one_mulVec]

/-- The contraction with the momentum column of C carries the two
identical derivative terms of the symmetric quadratic, with no j!
normalization in its polynomial evaluation. -/
theorem physical_centered_quadratic_momentum (ν g ε : ℝ) (U : Matrix Idx Idx ℝ) (C : Matrix J J ℝ)
    (sym : ∀ a b,C a b=C b a) (i : Idx) (x : Ph) :
    momentumD i (centeredEnergyQuadratic ν g ε U C) x=
      2*((fun d => C d (.inr i)) ⬝ᵥ energyChart U x) := by
  let v := momentumDirection (n:=n) (M:=M) i
  let X := fun t : ℝ => x+t • v
  let y := energyChart U x
  let e : J → ℝ := Pi.single (.inr i) 1
  have hx : HasDerivAt X v 0 := by simpa [X] using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x)
  have hc (a : J) : HasDerivAt (fun t => energyChart U (X t) a) (e a) 0 := by
    cases a with
    | inl k => simpa [energyChart,X,v,momentumDirection,e,Pi.single_apply] using hasDerivAt_const (0:ℝ) ((U *ᵥ x.1) k)
    | inr k =>
      have h := ((ContinuousLinearMap.proj (R:=ℝ) k).comp (ContinuousLinearMap.snd ℝ (Field n M) (Field n M))).hasFDerivAt.comp_hasDerivAt 0 hx
      simpa [energyChart,e,v,momentumDirection,Pi.single_apply] using h
  have hb (a b : J) : HasDerivAt (fun t => C a b*(energyChart U (X t) a*energyChart U (X t) b))
      (C a b*(e a*y b+y a*e b)) 0 := by
    simpa only [X,zero_smul,add_zero,y] using ((hc a).mul (hc b)).const_mul (C a b)
  have hd := ((HasDerivAt.fun_sum (u:=Finset.univ) (fun a _ => HasDerivAt.fun_sum (u:=Finset.univ) (fun b _ => hb a b))).sub_const
    (∫ z,energyQuadratic U C z ∂gibbs n M ν g ε))
  have hq := centered_energy_quadratic_poly ν g ε U C
  have hd' := (hq.temperate.1.differentiable (by simp) (X 0)).hasFDerivAt.comp_hasDerivAt 0 hx
  have heq := hd'.unique hd
  simp only [X,zero_smul,add_zero] at heq
  change fderiv ℝ _ x v=_; rw [heq]
  simp only [mul_add,Finset.sum_add_distrib,e,Pi.single_apply,mul_ite,ite_mul,zero_mul,mul_zero,one_mul,mul_one]
  rw [Finset.sum_comm (f:=fun a b : J => if a=Sum.inr i then C a b*y b else 0)]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true]
  simp_rw [sym (.inr i)]
  change _=2*(∑ d,C d (.inr i)*y d)
  ring

theorem physical_R2_polynomial_sign (ν g ε : ℝ) (U A : Matrix Idx Idx ℝ) (h : A*U=1)
    (C : Matrix J J ℝ) (sym : ∀ a b,C a b=C b a) :
    energyQuartic U (energyR2 A C)=fun x => -quarticAscent (centeredEnergyQuadratic ν g ε U C) x := by
  funext x
  rw [energyQuartic,energy_R2_evaluation]
  simp_rw [energy_position_read U A h]
  unfold quarticAscent
  simp_rw [physical_centered_quadratic_momentum ν g ε U C sym]
  have e (i : Idx) : x.1 i^3*(2*((fun d => C d (.inr i)) ⬝ᵥ energyChart U x))=
      2*(x.1 i^3*((fun d => C d (.inr i)) ⬝ᵥ energyChart U x)) := by ring
  simp_rw [e]; rw [←Finset.mul_sum]; ring

end
end SlabHeat3D
