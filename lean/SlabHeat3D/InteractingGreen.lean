import SlabHeat3D.GibbsGreen
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import SlabHeat3D.TrialGeneratorGrowth
namespace SlabHeat3D
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false

open scoped Matrix ComplexConjugate
variable {n M : ℕ} [NeZero M] {k l L : ℕ}
local notation "I" => Site n M
open scoped ContDiff ENat
local notation "Ph" => Phase n M

variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
    (hs : 3*ε<ν^4)

local notation "γ" => gibbs n M ν g ε

local notation "TG" => Function.HasTemperateGrowth

@[local fun_prop] private theorem tp (s : I) {f : Ph → ℝ} (hf : TG f) :
    TG (momentumD s f) := phase_direction_temperate hf _
@[local fun_prop] private theorem tq (s : I) {f : Ph → ℝ} (hf : TG f) :
    TG (positionD s f) := phase_direction_temperate hf _
attribute [local fun_prop] phase_momentum_temperate

private theorem mixed (s : I) {f : Ph → ℝ} (hf : TG f) (x : Ph) :
    momentumD s (positionD s f) x = positionD s (momentumD s f) x := by
  have h := hf.1.contDiffAt (x:=x)
  let q : Ph := (Pi.single s 1,0)
  let p := momentumDirection s
  have e (u v : Ph) : fderiv ℝ (fun y => fderiv ℝ f y u) x v =
      fderiv ℝ (fderiv ℝ f) x v u := by
    have d := (h.fderiv_right (m:=∞) (by simp)).differentiableAt (by simp)
    rw [(d.hasFDerivAt.clm_apply (hasFDerivAt_const (𝕜:=ℝ) u x)).fderiv]
    simp
  exact (e q p).trans ((h.isSymmSndFDerivAt (by simp; exact WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)) p q).trans (e p q).symm)

include hν hg he
private theorem site_green (s : I) {a f : Ph → ℝ} (ha : TG a) (hf : TG f) :
    (∫ x,a x*(x.2 s*positionD s f x-positionD s (energy ν g ε) x*momentumD s f x) ∂γ) =
    ∫ x,momentumD s a x*positionD s f x-positionD s a x*momentumD s f x ∂γ := by
  have hE : TG (energy (n:=n) (M:=M) ν g ε) := phase_energy_temperate ν g ε
  have int {b : Ph → ℝ} (h : TG b) := (physical_temperate_integrable hν hg he h).1
  have hp := gibbs_direction_ibp hν hg he (momentumDirection s) ha (tq s hf)
  have hq := gibbs_direction_ibp hν hg he (Pi.single s 1,0) ha (tp s hf)
  change (∫ x,a x*momentumD s (positionD s f) x ∂γ) =
    ∫ x,(a x*momentumD s (energy ν g ε) x-momentumD s a x)*positionD s f x ∂γ at hp
  change (∫ x,a x*positionD s (momentumD s f) x ∂γ) =
    ∫ x,(a x*positionD s (energy ν g ε) x-positionD s a x)*momentumD s f x ∂γ at hq
  simp_rw [mixed s hf,momentumD_energy,sub_mul] at hp
  simp_rw [sub_mul] at hq
  rw [integral_sub (int (by fun_prop)) (int (by fun_prop))] at hp hq
  simp only [mul_sub,←mul_assoc]
  rw [integral_sub (int (by fun_prop)) (int (by fun_prop)),
      integral_sub (int (by fun_prop)) (int (by fun_prop))]
  linarith only [hp,hq]

/-- R20 §2 before (175), with the original force and both physical ports. -/
theorem interacting_green {a f : Ph → ℝ} (ha : TG a) (hf : TG f) :
    (∫ x,a x*generator ν g ε 0 f x ∂γ) =
    ∫ x,(∑ s,(momentumD s a x*positionD s f x-positionD s a x*momentumD s f x)) -
      (∑ u : Face M,momentumD (left u) a x*momentumD (left u) f x) -
      (∑ u : Face M,momentumD (right u) a x*momentumD (right u) f x) ∂γ := by
  have hE : TG (fun x : Ph => hamiltonian ν g ε x.1 x.2) := phase_energy_temperate ν g ε
  have int {b : Ph → ℝ} (h : TG b) := (physical_temperate_integrable hν hg he h).1
  have hr (s : I) : TG (reservoir 1 s f) := by unfold reservoir; fun_prop
  simp only [generator,hamiltonDrift,zero_div,add_zero,sub_zero,mul_add,mul_sum]
  rw [integral_add (int (by fun_prop)) (int (by fun_prop)),
      integral_add (int (by fun_prop)) (int (by fun_prop)),
      integral_sub (int (by fun_prop)) (int (by fun_prop)),
      integral_sub (int (by fun_prop)) (int (by fun_prop))]
  rw [integral_finset_sum _ (fun _ _ => int (by fun_prop)),
      integral_finset_sum _ (fun _ _ => int (by fun_prop)),
      integral_finset_sum _ (fun _ _ => int (by fun_prop)),
      integral_finset_sum _ (fun _ _ => int (by fun_prop)),
      integral_finset_sum _ (fun _ _ => int (by fun_prop)),
      integral_finset_sum _ (fun _ _ => int (by fun_prop))]
  simp only [show (fun x : Ph => hamiltonian ν g ε x.1 x.2) = energy ν g ε from rfl,
    site_green hν hg he _ ha hf,gibbs_reservoir_form hν hg he _ ha hf,sum_neg_distrib]
  simp only [sub_eq_add_neg]

end
end SlabHeat3D
