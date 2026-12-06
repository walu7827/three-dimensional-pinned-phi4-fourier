import SlabHeat3D.WickFiltration
import SlabHeat3D.EnergyAppellGradient
namespace SlabHeat3D
open Finset MeasureTheory ProbabilityTheory Filter Set
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Interval Real Topology NNReal ENNReal InnerProductSpace ProbabilityTheory Matrix
variable {n M k : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "Mat" => Matrix (Site n M) (Site n M) ℝ
local notation "Ph" => Phase n M
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg he hs
local notation "ρ" => referenceGibbs U
open scoped ComplexConjugate

private theorem harmonic_lower_gram {d : ℕ} (a : Fin d → J) (b : Fin k → J) (lt : d<k) :
    energyAppellGram U ρ a b=0 := by
  induction d generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k => exact harmonic_empty_cross hν hg he hs a b
  | succ d ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [harmonic_gram_pair hν hg he hs]
      exact sum_eq_zero fun j _ => by rw [ih _ _ (by omega),mul_zero]

theorem harmonic_wick_grade (K : ComplexSlots J (k+1)) :
    IsGibbsGrade U ρ K (energyAppellTensor U ρ K) := by
  letI := harmonic_probability (n:=n) (M:=M) hν hg he hs
  refine ⟨appell_tensor_leading _ _ _,?_⟩
  rw [←appell_span_phase_polys U ρ U⁻¹ (physical_energy_root_inverse hν hg he hs).1]
  apply Submodule.span_le.mpr
  rintro f ⟨a,rfl⟩
  have h : (fun x => (energyAppell U ρ a.2 x:ℂ)) ∈
      orthogonalTests ρ (energyAppellTensor U ρ K) := by
    let p := fun (b : Fin (k+1) → J) x => energyAppell U ρ a.2 x*energyAppell U ρ b x
    have hi (b) : Integrable (fun x => (p b x:ℂ)*K b) ρ :=
      (harmonic_integrable hν hg he hs
        ((energy_appell_growth U ρ a.2).mul (energy_appell_growth U ρ b))).ofReal.mul_const _
    have e : (fun x => conj (energyAppell U ρ a.2 x:ℂ)*energyAppellTensor U ρ K x)=
        (fun x => ∑ b,(p b x:ℂ)*K b) := by
      funext x
      simp only [Complex.conj_ofReal,energyAppellTensor,mul_sum,p,Complex.ofReal_mul,mul_assoc]
    constructor
    · rw [e]
      exact integrable_finset_sum _ fun b _ => hi b
    · rw [e,integral_finset_sum _ (fun b _ => hi b)]
      apply sum_eq_zero
      intro b _
      rw [integral_mul_const,integral_complex_ofReal,
        show (∫ x,p b x ∂ρ)=0 from harmonic_lower_gram hν hg he hs a.2 b a.1.isLt,
        Complex.ofReal_zero,zero_mul]
  simpa only [normalizedAppell,div_eq_inv_mul,Complex.ofReal_mul,Pi.smul_def,smul_eq_mul] using
    (orthogonalTests ρ (energyAppellTensor U ρ K)).smul_mem
      (((Real.sqrt (a.1.val.factorial:ℝ))⁻¹:ℝ):ℂ) h

/-- R13 (110) on a polynomial with no grades above k+1. The output
is the Wick tensor K, the residual has lower degree, and the normal
equations hold against the full homogeneous Wick space. -/
def IsTopWickProjection (V : Mat) (f : Ph → ℂ) (K : ComplexSlots J (k+1)) : Prop :=
  let r := f-energyAppellTensor V (referenceGibbs V) K
  r ∈ phasePolys n M k ∧
    ∀ L : ComplexSlots J (k+1),r ∈ orthogonalTests (referenceGibbs V)
      (energyAppellTensor V (referenceGibbs V) L)

theorem harmonic_projection_of_lower {f : Ph → ℂ} {K : ComplexSlots J (k+1)}
    (h : f-energyAppellTensor U ρ K ∈ phasePolys n M k) :
    IsTopWickProjection U f K :=
  ⟨h,fun L => (harmonic_wick_grade hν hg he hs L).2 h⟩

end
end SlabHeat3D
