import SlabHeat3D.ReversedEndpoints
import SlabHeat3D.SourceAtZero
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open ProbabilityTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory
variable {n M : ℕ} [NeZero M] {ν g ε : ℝ}
local notation "Ω" => PreparedSample n M
local notation "μ₀" => preparedLaw n M ν g ε
local notation "G" => gibbs n M ν g ε
local notation "X" => microPath ν g ε 0
local notation "A" => equilibriumSourceAt (n:=n) (M:=M) ν g ε
local notation "R" => trueSource (n:=n) (M:=M) ν g ε
local notation "V" => slabVolume n M
local notation "P" => truePair (n:=n) (M:=M) ν g ε
local notation "K" => clockPair (n:=n) (M:=M) ν g ε
variable (hν : 0<ν) (hg : 0≤g) (he : 0≤ε) (hn : 0<n)
include hν hg he hn
local notation "H" => Lp ℂ 2 G
local notation "Y" => sourceVector (M:=M) hν hg he hn
local notation "L" => sourceFunctional (M:=M) hν hg he hn
local notation "S" => (fun x : Phase n M => sigma (Prod.snd x))
local notation "gen" => generator ν g ε 0
open Function
local notation "F" => clockFunctional (M:=M) hν hg he hn
local notation "N" => (n:ℝ)

theorem gibbs_source_power :
    (∫ x : Phase n M, (sigma x.2)^2 ∂G)=area M := by
  have k := transition_variation_identity (M:=M) hν hg he hn (le_refl (0:ℝ))
  change (∫ x, sigma x.2*R 0 x ∂G)/area M=_ at k
  rw [true_source_zero hν hg he,variation_zero hν hg he hn] at k
  have a : 0<area M := by have := NeZero.pos M; unfold area; positivity
  simp_rw [sq]
  exact (div_eq_one_iff_eq a.ne').mp k

theorem propagated_power_le (t : ℝ) :
    (∫ x, (R t x)^2 ∂G) ≤ area M := by
  letI := gibbs_probability (n:=n) (M:=M) hν hg he
  have p : MeasurePreserving (Prod.fst : Ω → Phase n M) μ₀ G := measurePreserving_fst
  have i := true_source_l2 (M:=M) hν hg he hn t
  have j := i.comp_measurePreserving p
  have m := equilibrium_source_memLp (M:=M) hν hg he hn t
  have e : (∫ z, A t z*(R t ∘ Prod.fst) z ∂μ₀)=∫ x, (R t x)^2 ∂G := by
    have k : Integrable (fun z => A t z*(R t ∘ Prod.fst) z) μ₀ := m.integrable_mul j
    unfold preparedLaw
    rw [integral_prod _ k]
    simp only [Function.comp_apply,integral_mul_const,sq]
    rfl
  have b := real_pair_square m j
  have q : (∫ z, ((R t ∘ Prod.fst) z)^2 ∂μ₀)=(∫ x, (R t x)^2 ∂G) :=
    p.hasLaw.integral_comp i.integrable_sq.aestronglyMeasurable
  rw [e,q,equilibrium_source_power hν hg he hn,gibbs_source_power hν hg he hn] at b
  have a : 0≤area M := sq_nonneg _
  nlinarith

theorem functional_power (t : ℝ) (f : H) :
    ‖P f t‖^2 ≤ area M*‖f‖^2 := by
  have e : ‖Y t‖^2=(∫ x, (R t x)^2 ∂G) := by
    rw [←real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [source_vector_ae hν hg he hn t] with x hx
    rw [hx,real_inner_self_eq_norm_sq,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  let p := momentumReverse_gibbs (n:=n) (M:=M) ν g ε
  rw [←functional_pair hν hg he hn]
  change ‖⟪Y t,Lp.compMeasurePreserving _ p f⟫_ℂ‖^2≤_
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm ..) 2).trans
  rw [mul_pow,Lp.norm_compMeasurePreserving,e]
  exact mul_le_mul_of_nonneg_right (propagated_power_le hν hg he hn t) (sq_nonneg _)

theorem normalized_pair_power (t : ℝ) (f : H) :
    ‖V⁻¹ • P f t‖^2 ≤ (‖f‖^2/V)/(N+1) := by
  rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  refine (mul_le_mul_of_nonneg_left (functional_power hν hg he hn t f) (sq_nonneg _)).trans_eq ?_
  have a : 0<area M := by have := NeZero.pos M; unfold area; positivity
  unfold slabVolume
  field_simp


end
end SlabHeat3D
