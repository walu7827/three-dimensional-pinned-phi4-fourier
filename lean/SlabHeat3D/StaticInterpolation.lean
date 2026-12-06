import SlabHeat3D.GibbsGap
import SlabHeat3D.GibbsGreen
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

/-- The insertion W_i in R7 (58). The self-consistent profile stays
fixed as the interpolation parameter varies. -/
def quarticInsertion (c : Conf) (i : I) (x : Ph) := x.1 i^4/4-3*c i*x.1 i^2/2

def staticWeight (ν g ε : ℝ) (c : Conf) (h : ℝ) (x : Ph) :=
  Real.exp (-hamiltonian ν g ε x.1 x.2+(h-1)*tiltEnergy ε c x.1)

def staticMass (ν g ε : ℝ) (c : Conf) (h : ℝ) := ∫ x,staticWeight ν g ε c h x

def staticLaw (ν g ε : ℝ) (c : Conf) (h : ℝ) : Measure Ph :=
  volume.withDensity fun x => ENNReal.ofReal (staticWeight ν g ε c h x/staticMass ν g ε c h)

theorem insertion_growth (c : Conf) (i : I) : TG (quarticInsertion c i) := by
  have a := phase_position_temperate i
  unfold quarticInsertion
  simp only [div_eq_mul_inv]
  exact ((a.pow 4).mul (.const _)).sub (((Function.HasTemperateGrowth.const _).mul
    (a.pow 2)).mul (.const _))

theorem tilt_as_insertions (ε : ℝ) (c : Conf) (x : Ph) :
    tiltEnergy ε c x.1= -ε*∑ i,quarticInsertion c i x := by
  rw [tiltEnergy,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by unfold quarticInsertion; ring

theorem tilt_growth (ε : ℝ) (c : Conf) : TG (fun x : Ph => tiltEnergy ε c x.1) := by
  simp_rw [tilt_as_insertions]
  exact (Function.HasTemperateGrowth.const _).mul
    (Function.HasTemperateGrowth.sum (f:=quarticInsertion c) (fun i _ => insertion_growth c i))

theorem static_weight_continuous (ν g ε : ℝ) (c : Conf) (h : ℝ) :
    Continuous (staticWeight ν g ε c h) := by
  unfold staticWeight hamiltonian potential tiltEnergy
  fun_prop

theorem static_weight_harmonic (ν g ε : ℝ) (c : Conf) (x : Ph) :
    staticWeight ν g ε c 0 x=
      Real.exp (-(x.1 ⬝ᵥ (hartreeMatrix ν g ε c *ᵥ x.1)+x.2 ⬝ᵥ x.2)/2) := by
  rw [staticWeight,←energy_gap]
  congr 1
  ring

theorem static_law_actual (ν g ε : ℝ) (c : Conf) :
    staticLaw ν g ε c 1=gibbs n M ν g ε := by
  simp [staticLaw,staticMass,staticWeight,gibbs,partition,weight]

include he in
theorem static_weight_domination (ν g : ℝ) (c : Conf) (hc : ∀ i,0≤c i)
    {h : ℝ} (hh : h ∈ J₀) (x : Ph) :
    staticWeight ν g ε c h x≤weight ν g 0 x.1 x.2 := by
  have e : hamiltonian ν g ε x.1 x.2=hamiltonian ν g 0 x.1 x.2+
      ∑ i,ε*x.1 i^4/4 := by
    simp only [hamiltonian,potential,zero_mul,zero_div,add_zero,Finset.sum_add_distrib]
    ring
  rw [staticWeight,weight,Real.exp_le_exp,e]
  have t : (h-1)*tiltEnergy ε c x.1≤∑ i,ε*x.1 i^4/4 := by
    rw [tiltEnergy,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have u := mul_nonneg (sub_nonneg.mpr hh.2)
      (mul_nonneg he (mul_nonneg (hc i) (sq_nonneg (x.1 i))))
    have v := mul_nonneg hh.1 (mul_nonneg he (show 0≤x.1 i^4 by positivity))
    linarith only [u,v]
  linarith only [t]

include hν hg he in
theorem static_weight_integrable (c : Conf) (hc : ∀ i,0≤c i) {h : ℝ} (hh : h ∈ J₀)
    {f : Ph → ℝ} (hf : TG f) :
    Integrable (fun x => staticWeight ν g ε c h x*f x) := by
  apply (physical_temperate_integrable hν hg (le_refl (0:ℝ)) hf).2.mono
    (((static_weight_continuous ν g ε c h).mul hf.1.continuous).aestronglyMeasurable)
  apply ae_of_all
  intro x
  simp only [Pi.mul_apply,norm_mul,Real.norm_eq_abs]
  rw [abs_of_pos (show 0<staticWeight ν g ε c h x from Real.exp_pos _),
    abs_of_pos (show 0<weight ν g 0 x.1 x.2 from Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_right (static_weight_domination he ν g c hc hh x) (abs_nonneg _)


end
end SlabHeat3D
