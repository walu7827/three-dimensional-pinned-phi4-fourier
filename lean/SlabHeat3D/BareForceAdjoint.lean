import SlabHeat3D.BareTestGrowth
import SlabHeat3D.BareMomentumParts
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate Matrix
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open Fin.CommRing
open Matrix
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "Sq" => Matrix J J ℂ
variable {ν : ℝ}
local notation "U" => bareRoot ν n M
local notation "Ph" => Phase n M
local notation "Z" => EuclideanSpace ℝ J
local notation "TG" => Function.HasTemperateGrowth
local notation "γ" => energyNormal J

private theorem kick_product (ν : ℝ) (i : I) {f g : Ph → ℂ} (a : TG f) (b : TG g) (x : Ph) :
    fderiv ℝ (fun y => bareKick ν i y*(f y*g y)) x (momentumDirection i)=
      f x*(bareKick ν i x*fderiv ℝ g x (momentumDirection i))+
        (bareKick ν i x*fderiv ℝ f x (momentumDirection i))*g x := by
  have d := ((bare_kick_growth ν i).1.differentiable (by simp) x).hasFDerivAt.mul
    ((a.1.differentiable (by simp) x).hasFDerivAt.mul (b.1.differentiable (by simp) x).hasFDerivAt)
  change fderiv ℝ (bareKick ν i * (f*g)) x (momentumDirection i)=_
  rw [d.fderiv]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,
    bare_kick_direction]
  ring

/-- Gaussian momentum adjoint in R9 (78), with the multiplication
term retained. Both tests are evaluated on the same physical state. -/
theorem bare_force_adjoint (ν : ℝ) {f g : Ph → ℂ} (a : TG f) (b : TG g) :
    (∫ x,f x*hartreePerturbation (bareVariance ν) g x ∂bareLaw ν)=
      -(∫ x,hartreePerturbation (bareVariance ν) f x*g x ∂bareLaw ν)-
        ∫ x,bareScore ν x*(f x*g x) ∂bareLaw ν := by
  let F := fun i x => bareKick ν i x*(f x*g x)
  have h (i) : TG (F i) := (bare_kick_growth ν i).mul (a.mul b)
  have u (i) : Integrable (fun x => fderiv ℝ (F i) x (momentumDirection i)) (bareLaw ν) :=
    bare_integrable ν (bare_direction_growth (h i) _)
  have v (i) : Integrable (fun x => (x.2 i:ℂ)*F i x) (bareLaw ν) :=
    bare_integrable ν ((bare_complex_growth (phase_momentum_temperate i)).mul (h i))
  have e : (∫ x,f x*hartreePerturbation (bareVariance ν) g x ∂bareLaw ν)+
      (∫ x,hartreePerturbation (bareVariance ν) f x*g x ∂bareLaw ν)=
      -(∫ x,bareScore ν x*(f x*g x) ∂bareLaw ν) := by
    have l : Integrable (fun x => f x*hartreePerturbation (bareVariance ν) g x) (bareLaw ν) :=
      bare_integrable ν (a.mul (bare_perturbation_growth ν b))
    have r : Integrable (fun x => hartreePerturbation (bareVariance ν) f x*g x) (bareLaw ν) :=
      bare_integrable ν ((bare_perturbation_growth ν a).mul b)
    rw [←integral_add l r,←integral_neg]
    have q := sum_congr (s₁:=univ) rfl (fun i _ => bare_momentum_parts ν i (h i))
    rw [←integral_finset_sum _ (fun i _ => u i),←integral_finset_sum _ (fun i _ => v i)] at q
    refine Eq.trans (integral_congr_ae ?_) (q.trans (integral_congr_ae ?_))
    · filter_upwards with x
      simp only [F,kick_product ν _ a b,sum_add_distrib]
      simp only [hartreePerturbation,mul_sum,sum_mul,bareKick]
    · filter_upwards with x
      simp only [F,bareScore,neg_mul,neg_neg,sum_mul,mul_assoc]
  linear_combination e

end
end SlabHeat3D
