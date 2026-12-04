import SlabHeat3D.TrialCombination
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open ProbabilityTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory
open Function
variable {n M : ℕ} [NeZero M] {ι : Type*}
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
local notation "G" => gibbs n M ν g ε
local notation "H" => Lp ℂ 2 G
local notation "L" => generator ν g ε 0

def trialVector {a : Phase n M → ℝ} (h : HasTemperateGrowth a) : H :=
  ((physical_trial_L2 hν hg he h).ofReal (K:=ℂ)).toLp _

def generatedVector {a : Phase n M → ℝ} (h : HasTemperateGrowth a) : H :=
  trialVector hν hg he (physical_trial_generator_temperate ν g ε 0 h)

theorem trial_sum_ae (s : Finset ι) (c : ι → ℂ) {a : ι → Phase n M → ℝ}
    (h : ∀ i, HasTemperateGrowth (a i)) :
    ((∑ i ∈ s, c i • trialVector hν hg he (h i) : H) : Phase n M → ℂ) =ᵐ[G]
      (fun x => ∑ i ∈ s, c i*(a i x:ℂ)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Lp.coeFn_zero ℂ 2 G
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    filter_upwards [Lp.coeFn_add (c i • trialVector hν hg he (h i))
      (∑ j ∈ s, c j • trialVector hν hg he (h j)),
      Lp.coeFn_smul (c i) (trialVector hν hg he (h i)),
      ((physical_trial_L2 hν hg he (h i)).ofReal (K:=ℂ)).coeFn_toLp,ih] with x u v w e
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at u v
    rw [u,v,e]
    unfold trialVector
    rw [w]
    rfl

theorem trial_on_generator (s : Finset ι) (c : ι → ℂ) {a : ι → Phase n M → ℝ}
    (h : ∀ i, HasTemperateGrowth (a i)) :
    OnGenerator ν g ε (∑ i ∈ s, c i • trialVector hν hg he (h i))
      (∑ i ∈ s, c i • generatedVector hν hg he (h i)) := by
  have split (b : ι → ℝ) :
      (∑ i ∈ s, c i*(b i:ℂ)) =
        ((∑ i ∈ s, (c i).re*b i : ℝ):ℂ)+
        ((∑ i ∈ s, (c i).im*b i : ℝ):ℂ)*Complex.I := by
    simp only [Complex.ofReal_sum,Complex.ofReal_mul,Finset.sum_mul,←Finset.sum_add_distrib]
    refine sum_congr rfl (fun i _ => ?_)
    nth_rw 1 [←Complex.re_add_im (c i)]
    ring
  refine ⟨_,_,trial_sum_growth s (fun i => (c i).re) h,
    trial_sum_growth s (fun i => (c i).im) h,?_,?_⟩
  · exact (trial_sum_ae hν hg he s c h).trans
      (Eventually.of_forall (fun x => split (fun i => a i x)))
  · refine (trial_sum_ae hν hg he s c
      (fun i => physical_trial_generator_temperate ν g ε 0 (h i))).trans ?_
    apply Eventually.of_forall
    intro x
    dsimp only
    rw [trial_sum_generator ν g ε 0 s _ h,trial_sum_generator ν g ε 0 s _ h]
    exact split (fun i => L (a i) x)


end
end SlabHeat3D
