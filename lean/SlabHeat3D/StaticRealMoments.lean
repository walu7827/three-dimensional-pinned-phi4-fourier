import SlabHeat3D.StaticEvenMoments
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open ProbabilityTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory
open scoped Matrix
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "Ph" => Phase n M
local notation "Conf" => Field n M
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
local notation "G" => gibbs n M ν g ε
local notation "K" => hartreeMatrix ν g 0 (0 : Field n M)
local notation "J₀" => Set.Icc (0:ℝ) 1
local notation "TG" => Function.HasTemperateGrowth
variable (c : Field n M) (hc : ∀ i,0≤c i) {h : ℝ} (hh : h ∈ J₀)
local notation "w" => staticWeight ν g ε c
local notation "Z" => staticMass ν g ε c
local notation "μ" => staticLaw ν g ε c

private theorem real_moment_of_even {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω]
    [BorelSpace Ω] {ρ : Measure Ω} [IsProbabilityMeasure ρ] {f : Ω → ℝ} (hf : Continuous f)
    {p T : ℝ} (hp : 1≤p) (ht : 0<T) {k : ℕ} (hk : p≤(k:ℝ)) (even : Even k)
    (hi : Integrable (fun x => f x^k) ρ) (hb : (∫ x,f x^k ∂ρ)≤T^k) :
    Integrable (fun x => |f x|^p) ρ ∧ (∫ x,|f x|^p ∂ρ)^p⁻¹≤2*T := by
  have hp' : 0<p := zero_lt_one.trans_le hp
  have maj (x) : |f x|^p≤T^p*(1+f x^k/T^k) := by
    let u := |f x|/T
    have hu : 0≤u := by unfold u; positivity
    have e : u^p≤1+u^k := by
      rcases le_total u 1 with l|l
      · exact (Real.rpow_le_one hu l hp'.le).trans (le_add_of_nonneg_right (pow_nonneg hu _))
      · exact (Real.rpow_le_rpow_of_exponent_le l hk).trans (by
          rw [Real.rpow_natCast]; exact le_add_of_nonneg_left zero_le_one)
    unfold u at e
    rw [Real.div_rpow (abs_nonneg _) ht.le,div_pow,even.pow_abs] at e
    exact (div_le_iff₀' (Real.rpow_pos_of_pos ht p)).mp e
  have a : Integrable (fun x => T^p*(1+f x^k/T^k)) ρ :=
    ((integrable_const (1:ℝ)).add (hi.div_const _)).const_mul _
  have j : Integrable (fun x => |f x|^p) ρ :=
    a.mono' ((Real.continuous_rpow_const hp'.le).comp hf.abs).aestronglyMeasurable
      (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
        exact maj x)
  refine ⟨j,?_⟩
  have e := integral_mono j a maj
  rw [integral_const_mul,integral_add (integrable_const _) (hi.div_const _),integral_div,
    integral_const,probReal_univ,one_smul] at e
  have d : (∫ x,f x^k ∂ρ)/T^k≤1 := (div_le_one (by positivity)).mpr hb
  have l : (∫ x,|f x|^p ∂ρ)≤(2*T)^p := by
    rw [Real.mul_rpow (by norm_num) ht.le,mul_comm _ (T^p)]
    apply e.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have t := Real.rpow_le_rpow_of_exponent_le (show (1:ℝ)≤2 by norm_num) hp
    rw [Real.rpow_one] at t
    linarith
  exact (Real.rpow_le_rpow (integral_nonneg (fun _ => by positivity)) l (by positivity : 0≤p⁻¹)).trans_eq
    (Real.rpow_rpow_inv (by positivity) hp'.ne')

include hν hg he hc hh in
/-- R21 §2, first sentence, for every real p ≥ 1. Integrability is
explicit so no default value of a nonintegrable integral can enter. -/
theorem static_site_real_moments (i : I) {p : ℝ} (hp : 1≤p) :
    Integrable (fun x => |x.1 i|^p) (μ h) ∧ Integrable (fun x => |x.2 i|^p) (μ h) ∧
    (∫ x,|x.1 i|^p ∂μ h)^p⁻¹+(∫ x,|x.2 i|^p ∂μ h)^p⁻¹≤
      4*Real.sqrt ((1+1/ν^2)*5)*Real.sqrt p := by
  letI := static_probability hν hg he c hc hh
  let k := ⌈p⌉₊
  let T := Real.sqrt (momentScale ν k)
  have hp' : 0≤p := zero_le_one.trans hp
  have m := moment_scale_one ν k
  have ht : 0<T := Real.sqrt_pos.mpr (zero_lt_one.trans_le m)
  have eq : T^(2*k)=momentScale ν k^k := by
    rw [pow_mul,show T^2=momentScale ν k from Real.sq_sqrt (zero_le_one.trans m)]
  have hk : p≤((2*k:ℕ):ℝ) := by
    push_cast
    linarith only [hp',show p≤(k:ℝ) from Nat.le_ceil p]
  obtain ⟨a,b⟩ := static_even_moments hν hg he c hc hh k i
  have q := real_moment_of_even (phase_position_temperate i).1.continuous hp ht hk
    (even_two.mul_right k) (static_integrable hν hg he c hc hh ((phase_position_temperate i).pow _))
    (a.trans_eq eq.symm)
  have z := real_moment_of_even (phase_momentum_temperate i).1.continuous hp ht hk
    (even_two.mul_right k) (static_integrable hν hg he c hc hh ((phase_momentum_temperate i).pow _))
    (b.trans_eq eq.symm)
  have t : T≤Real.sqrt ((1+1/ν^2)*5)*Real.sqrt p := by
    rw [←Real.sqrt_mul (by positivity),mul_assoc]
    apply Real.sqrt_le_sqrt
    unfold momentScale
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have u : (k:ℝ)<p+1 := Nat.ceil_lt_add_one hp'
    linarith
  exact ⟨q.1,z.1,(add_le_add q.2 z.2).trans (by linarith only [t])⟩


end
end SlabHeat3D
