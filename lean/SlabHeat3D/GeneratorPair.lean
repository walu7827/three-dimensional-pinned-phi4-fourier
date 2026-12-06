import SlabHeat3D.ReversedEndpoints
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

/-- Complexification of the original zero-bias differential expression on
temperate tests, with equality of representatives in the true Gibbs law. -/
def OnGenerator (ν g ε : ℝ) (f l : Lp ℂ 2 (gibbs n M ν g ε)) : Prop :=
  ∃ a b : Phase n M → ℝ, HasTemperateGrowth a ∧ HasTemperateGrowth b ∧
    (f : Phase n M → ℂ)=ᵐ[gibbs n M ν g ε] (fun x => (a x:ℂ)+(b x:ℂ)*Complex.I) ∧
    (l : Phase n M → ℂ)=ᵐ[gibbs n M ν g ε] (fun x =>
      (generator ν g ε 0 a x:ℂ)+(generator ν g ε 0 b x:ℂ)*Complex.I)

theorem weak_source_derivative {a : Phase n M → ℝ} (ha : HasTemperateGrowth a)
    {t : ℝ} (ht : 0<t) :
    HasDerivAt (microPair ν g ε S a) (microPair ν g ε S (gen a) t) t := by
  have m := physical_source_mem (M:=M) hν hg he hn
  have l := physical_trial_generator_temperate ν g ε 0 ha
  have c := physical_micro_pair_continuous hν hg he hn m l.1.continuous
    (physical_trial_L2 hν hg he l)
  have d := intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable (μ:=volume) 0 t)
    c.stronglyMeasurable.stronglyMeasurableAtFilter c.continuousAt
  apply (d.add_const (∫ x, sigma x.2*a x ∂G)).congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds ht] with u hu
  exact sub_eq_iff_eq_add.mp (physical_micro_pair_dynkin hν hg he hn
    sigma_phase_continuous.measurable m ha hu.le)

theorem functional_components {a b : Phase n M → ℝ} (ha : HasTemperateGrowth a)
    (hb : HasTemperateGrowth b) {f : H}
    (e : (f : Phase n M → ℂ)=ᵐ[G] (fun x => (a x:ℂ)+(b x:ℂ)*Complex.I))
    {t : ℝ} (ht : 0≤t) :
    L t f=(microPair ν g ε S a t:ℂ)+(microPair ν g ε S b t:ℂ)*Complex.I := by
  let p := momentumReverse_gibbs (n:=n) (M:=M) ν g ε
  have q := p.quasiMeasurePreserving.ae_eq e
  have k := complex_pair_parts ((Lp.memLp f).comp_measurePreserving p) (true_source_l2 hν hg he hn t)
  rw [functional_pair,←reversed_real_pair hν hg he hn ha.1.continuous.measurable
    (physical_trial_L2 hν hg he ha) ht,←reversed_real_pair hν hg he hn hb.1.continuous.measurable
    (physical_trial_L2 hν hg he hb) ht]
  apply Complex.ext
  · simp only [Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,Complex.ofReal_im,
      mul_zero,zero_mul,sub_zero,add_zero]
    refine k.1.trans (integral_congr_ae ?_)
    filter_upwards [q] with x hx
    rw [hx]
    simp
  · simp only [Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.I_im,Complex.ofReal_re,
      mul_one,zero_mul,add_zero,zero_add]
    refine k.2.trans (integral_congr_ae ?_)
    filter_upwards [q] with x hx
    rw [hx]
    simp

theorem generator_pair_derivative {f l : H} (p : OnGenerator ν g ε f l) {t : ℝ} (ht : 0<t) :
    HasDerivAt (fun u => L u f) (L t l) t := by
  obtain ⟨a,b,ha,hb,e,k⟩ := p
  rw [functional_components hν hg he hn (physical_trial_generator_temperate ν g ε 0 ha)
    (physical_trial_generator_temperate ν g ε 0 hb) k ht.le]
  apply ((weak_source_derivative hν hg he hn ha ht).ofReal_comp.add
    ((weak_source_derivative hν hg he hn hb ht).ofReal_comp.mul_const Complex.I)).congr_of_eventuallyEq
  exact (eventually_gt_nhds ht).mono fun _ hu => functional_components hν hg he hn ha hb e hu.le


end
end SlabHeat3D
