import SlabHeat3D.ExactGradeRise
import SlabHeat3D.GradeGrowth
import SlabHeat3D.EnergyInsertion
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
open scoped ComplexConjugate

local notation "Pol" => ParityPolynomial (Phase n M)
local notation "TG" => Function.HasTemperateGrowth

/-- R1, the coefficient B of ε relative to the self-consistent harmonic
drift. Both actions in R13 (110) use this same unscaled operator. -/
def hartreePerturbation (c : Field n M) (f : Ph → ℂ) (x : Ph) :=
  ∑ i,((3*c i*x.1 i-x.1 i^3:ℝ):ℂ)*fderiv ℝ f x (momentumDirection i)

private theorem momentum_term_degree {r : ℕ} {l : Ph → ℝ} (hl : Pol (r+1) l)
    (i : Site n M) {f : Ph → ℂ} (hf : f ∈ phasePolys n M k) :
    (fun x => (l x:ℂ)*fderiv ℝ f x (momentumDirection i)) ∈ phasePolys n M (k+r) := by
  unfold phasePolys at hf
  induction hf using Submodule.span_induction with
  | mem f h =>
    obtain ⟨d,hd,p,hp,rfl⟩ := h
    have a : Pol (d+r) (fun x => l x*ParityPolynomial.directional (momentumDirection i) p x) := by
      cases d with
      | zero => rw [hp.derivative_zero]; simpa using ParityPolynomial.zero (E:=Ph) r
      | succ d => simpa only [show r+1+d=d.succ+r by omega] using hl.mul (hp.derivative (momentumDirection i))
    refine Submodule.subset_span ⟨d+r,by omega,_,a,?_⟩
    funext x
    rw [←show Complex.ofRealCLM ∘ p=(fun y => (p y:ℂ)) from rfl,
      (Complex.ofRealCLM.hasFDerivAt.comp x
        (hp.temperate.1.differentiable (by simp) x).hasFDerivAt).fderiv,Complex.ofReal_mul]
    rfl
  | zero => simp; exact Submodule.zero_mem _
  | add p q hp hq a b =>
    have dp := (phase_polys_growth (show p ∈ phasePolys n M k from hp)).1.differentiable (by simp)
    have dq := (phase_polys_growth (show q ∈ phasePolys n M k from hq)).1.differentiable (by simp)
    simp_rw [fun x => fderiv_add (dp x) (dq x),ContinuousLinearMap.add_apply,mul_add]
    exact Submodule.add_mem _ a b
  | smul z p hp a =>
    have dp := (phase_polys_growth (show p ∈ phasePolys n M k from hp)).1.differentiable (by simp)
    simp_rw [fun x => ((dp x).hasFDerivAt.const_smul z).fderiv,
      ContinuousLinearMap.smul_apply,smul_eq_mul,mul_left_comm _ z]
    exact Submodule.smul_mem _ z a

theorem hartree_perturbation_degree (c : Field n M) {f : Ph → ℂ} (hf : f ∈ phasePolys n M k) :
    hartreePerturbation c f ∈ phasePolys n M (k+2) := by
  unfold hartreePerturbation
  rw [←Finset.sum_fn]
  apply Submodule.sum_mem
  intro i _
  exact momentum_term_degree (r:=2)
    (((phase_position_polynomial i).scale (3*c i)).pad.sub ((phase_position_polynomial i).pow 3)) i hf

theorem hartree_perturbation_sub (c : Field n M) {f p : Ph → ℂ} (hf : TG f) (hp : TG p) :
    hartreePerturbation c (f-p)=hartreePerturbation c f-hartreePerturbation c p := by
  funext x
  rw [hartreePerturbation,fderiv_sub (hf.1.differentiable (by simp) x)
    (hp.1.differentiable (by simp) x)]
  simp only [ContinuousLinearMap.sub_apply,mul_sub,sum_sub_distrib,Pi.sub_apply,hartreePerturbation]

private theorem cubic_component {f : Ph → ℂ} (hf : TG f) (p : ℂ →L[ℝ] ℝ) (x : Ph) :
    p (∑ i,((x.1 i^3:ℝ):ℂ)*fderiv ℝ f x (momentumDirection i))=
      quarticAscent (p ∘ f) x := by
  rw [map_sum,quarticAscent]
  apply sum_congr rfl
  intro i _
  rw [←Complex.real_smul,map_smul,smul_eq_mul,momentumD,
    (p.hasFDerivAt.comp x (hf.1.differentiable (by simp) x).hasFDerivAt).fderiv]
  rfl

/-- R9 §3. The three new position legs give the entire rise. The
self-consistent linear subtraction stays at the input degree. -/
theorem hartree_top_remainder (c : Field n M) (V A : Mat) (inv : A*V=1)
    (K : ComplexSlots J (k+1)) :
    hartreePerturbation c (energyTop V K)-energyTop V (complexRaise A K) ∈
      phasePolys n M (k+1) := by
  have h := parts_phase (top_degree_parts V K)
  have e := top_parts V (complexRaise A K)
  rw [complex_raise_re,complex_raise_im,energy_insert_exact V A inv,
    energy_insert_exact V A inv,←(top_parts V K).1,←(top_parts V K).2] at e
  have eq (x : Ph) : energyTop V (complexRaise A K) x=
      -(∑ i,((x.1 i^3:ℝ):ℂ)*fderiv ℝ (energyTop V K) x (momentumDirection i)) := by
    apply Complex.ext
    · exact (congrFun e.1 x).trans (congrArg Neg.neg
        (cubic_component (phase_polys_growth h) Complex.reCLM x).symm)
    · exact (congrFun e.2 x).trans (congrArg Neg.neg
        (cubic_component (phase_polys_growth h) Complex.imCLM x).symm)
  have a : hartreePerturbation c (energyTop V K)-energyTop V (complexRaise A K)=
      ∑ i,fun x => ((3*c i*x.1 i:ℝ):ℂ)*fderiv ℝ (energyTop V K) x (momentumDirection i) := by
    funext x
    simp only [Pi.sub_apply,eq,hartreePerturbation,Complex.ofReal_sub,sub_mul,sum_sub_distrib,sum_apply]
    abel
  rw [a]
  exact Submodule.sum_mem _ fun i _ =>
    momentum_term_degree (r:=0) ((phase_position_polynomial i).scale (3*c i)) i h

end
end SlabHeat3D
