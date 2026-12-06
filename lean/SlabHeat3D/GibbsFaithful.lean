import SlabHeat3D.SlotObservable
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open ProbabilityTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory
open scoped Matrix
variable {n M d : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Ph" => Phase n M
local notation "Pol" => ParityPolynomial (Phase n M)

variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
local notation "G" => gibbs n M ν g ε
local notation "H" => Lp ℝ 2 G
local notation "π₁" => gibbsGradeProjection (n:=n) (M:=M) hν hg he
local notation "Q" => gibbsNextGrade (n:=n) (M:=M) hν hg he
local notation "v" => realTrial hν hg he

include hν hg he in
theorem gibbs_continuous_faithful {f k : Ph → ℝ} (hf : Continuous f) (hk : Continuous k)
    (e : f =ᵐ[G] k) : f=k := by
  apply Measure.eq_of_ae_eq (μ:=volume) _ hf hk
  have c := ((weight_continuous (n:=n) (M:=M) ν g ε).div_const
    (partition n M ν g ε)).measurable.ennreal_ofReal
  have p := partition_pos (n:=n) (M:=M) hν hg he
  filter_upwards [(ae_withDensity_iff c).mp e] with x w
  exact w (ne_of_gt (ENNReal.ofReal_pos.mpr (div_pos (Real.exp_pos _) p)))

theorem real_trial_faithful {f k : Ph → ℝ}
    (hf : Function.HasTemperateGrowth f) (hk : Function.HasTemperateGrowth k)
    (e : v hf=v hk) : f=k := by
  apply gibbs_continuous_faithful hν hg he hf.1.continuous hk.1.continuous
  have w : (v hf : Ph → ℝ) =ᵐ[G] (v hk : Ph → ℝ) := by rw [e]
  exact (physical_trial_L2 hν hg he hf).coeFn_toLp.symm.trans
    (w.trans (physical_trial_L2 hν hg he hk).coeFn_toLp)


end
end SlabHeat3D
