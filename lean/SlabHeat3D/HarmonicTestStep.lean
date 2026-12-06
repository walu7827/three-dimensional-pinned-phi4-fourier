import SlabHeat3D.AppellDirection
import SlabHeat3D.HarmonicDirections
import SlabHeat3D.MarkedAppellIntegral
namespace SlabHeat3D
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false

open scoped Matrix ComplexConjugate
variable {n M : ℕ} [NeZero M] {k l L : ℕ}
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Ph" => Phase n M
local notation "T" => DegreeIndex J L
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
    (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg he hs
local notation "γ" => gibbs n M ν g ε
local notation "D" => Real.exp (chartExponent ν g (variationExponent ν g)*((L:ℝ)+1)^2)
local notation "ρ" => referenceGibbs U
local notation "v" => hartreeProfile n M hν hg he hs
local notation "TG" => Function.HasTemperateGrowth
variable {α : Type*} [DecidableEq α] {s : Finset α}

variable [Fintype α] (F : α → Phase n M →L[ℝ] ℝ)
local notation "Y" => fun i x => F i x

def harmonicTest (p : Ph → ℝ) (s : Finset α) :=
  ∫ x,p x*appellCoefficient ρ Y s x ∂ρ

local notation "A" => appellCoefficient ρ Y
local notation "W" => harmonicTest hν hg he hs F

omit [Fintype α] in
theorem harmonic_test_unit (w : α → ℝ) : W (fun _ => 1)=connectedLegs w 0 := by
  letI := harmonic_probability (n:=n) (M:=M) hν hg he hs
  rw [connected_legs_zero]
  funext b
  simp only [harmonicTest,one_mul,emptyCoefficient]
  by_cases h : b=∅
  · subst b
    have e (x : Ph) : A ∅ x=1 := by
      have t := congrFun (appell_normalization ρ Y x) ∅
      rw [subset_product_empty] at t
      simpa [labelMoment,labelProduct] using t
    simp [e]
  rw [if_neg h]
  exact (appell_centered ρ Y (fun s => harmonic_integrable hν hg he hs (linear_label_growth F s))
    (nonempty_iff_ne_empty.mpr h)).2

/-- In the harmonic reference law a Wick leg must be paired with
one external label. The derivative term removes the internal pair. -/
theorem harmonic_test_step (l : Ph →L[ℝ] ℝ) {p r : Ph → ℝ} (hp : TG p) (hr : TG r)
    (dr : ∀ x,fderiv ℝ p x (harmonicVector U l)=r x) :
    W (fun x => l x*p x-r x)=contractOne (fun j => F j (harmonicVector U l)) (W p) := by
  funext b
  let d := harmonicVector U l
  have ha := linear_appell_growth F ρ b
  have e (x : Ph) : fderiv ℝ (fun y => p y*A b y) x d=
      r x*A b x+∑ j ∈ b,F j d*(p x*A (b.erase j) x) := by
    have a := ((hp.1.differentiable (by simp) x).hasFDerivAt).mul
      ((ha.1.differentiable (by simp) x).hasFDerivAt)
    change fderiv ℝ (p*A b) x d=_
    rw [a.fderiv]
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,
      linear_appell_direction,d,dr,mul_sum]
    simp only [mul_comm,mul_left_comm,add_comm]
  have h := harmonic_linear_parts hν hg he hs l (hp.mul ha)
  have t : Integrable (fun x => r x*A b x) ρ := harmonic_integrable hν hg he hs (hr.mul ha)
  have u : Integrable (fun x => l x*p x*A b x) ρ := harmonic_integrable hν hg he hs ((l.hasTemperateGrowth.mul hp).mul ha)
  have g (j : α) : Integrable (fun x => F j d*(p x*A (b.erase j) x)) ρ := (harmonic_integrable hν hg he hs
    (hp.mul (linear_appell_growth F ρ (b.erase j)))).const_mul (F j d)
  change (∫ x,p x*A b x*l x ∂ρ)=(∫ x,fderiv ℝ (fun y => p y*A b y) x d ∂ρ) at h
  simp_rw [e] at h
  rw [integral_add t (integrable_finset_sum b (fun j _ => g j)),
    integral_finset_sum b (fun j _ => g j)] at h
  simp only [integral_const_mul] at h
  rw [harmonicTest]
  simp only [sub_mul]
  rw [integral_sub u t]
  simp_rw [show ∀ x,l x*p x*A b x=p x*A b x*l x from fun x => by ring]
  rw [h,add_sub_cancel_left]
  rfl

end
end SlabHeat3D
