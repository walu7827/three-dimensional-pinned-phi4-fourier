import SlabHeat3D.MovingTrials
import SlabHeat3D.QuarticGradeReturn
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open ProbabilityTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory
open Function
variable {n M : ℕ} [NeZero M] {ν g ε : ℝ}
local notation "Ph" => Phase n M
local notation "Pol" => ParityPolynomial (Phase n M)
local notation "G" => gibbs n M ν g ε
local notation "R" => Lp ℝ 2 G
local notation "S" => (fun x : Ph => sigma (Prod.snd x))
variable (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
local notation "P" => gibbsPolynomialSpace (n:=n) (M:=M) hν hg he
local notation "T" => trialVector hν hg he

def realTrial {a : Ph → ℝ} (h : HasTemperateGrowth a) : R :=
  (physical_trial_L2 hν hg he h).toLp a

local notation "v" => realTrial hν hg he

theorem real_trial_inner {a b : Ph → ℝ} (ha : HasTemperateGrowth a) (hb : HasTemperateGrowth b) :
    ⟪v ha,v hb⟫_ℝ = ∫ x, a x*b x ∂G := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(physical_trial_L2 hν hg he ha).coeFn_toLp,
    (physical_trial_L2 hν hg he hb).coeFn_toLp] with x e f
  unfold realTrial
  rw [e,f]
  exact mul_comm _ _

theorem real_trial_complex {a : Ph → ℝ} (ha : HasTemperateGrowth a) :
    Complex.ofRealCLM.compLpL 2 G (v ha)=T ha := by
  apply Lp.ext
  filter_upwards [Complex.ofRealCLM.coeFn_compLpL (v ha),
    (physical_trial_L2 hν hg he ha).coeFn_toLp,
    ((physical_trial_L2 hν hg he ha).ofReal (K:=ℂ)).coeFn_toLp] with x e f g
  rw [e]
  unfold realTrial trialVector
  rw [f,g]
  rfl

theorem real_trial_mem {d : ℕ} {a : Ph → ℝ} (ha : Pol d a) :
    v ha.temperate ∈ P d := ⟨⟨a,ha⟩,rfl⟩

theorem real_trial_orthogonal {d : ℕ} {a : Ph → ℝ} (ha : HasTemperateGrowth a) :
    v ha ∈ (P d)ᗮ ↔ ∀ b, Pol d b → (∫ x, b x*a x ∂G)=0 := by
  rw [Submodule.mem_orthogonal]
  constructor
  · intro h b hb
    rw [←real_trial_inner hν hg he hb.temperate ha]
    exact h _ (real_trial_mem hν hg he hb)
  · rintro h _ ⟨b,rfl⟩
    have hb : Pol d b.val := b.property
    exact (real_trial_inner hν hg he hb.temperate ha).trans (h _ hb)

theorem sigma_polynomial : Pol 2 S := by
  have e (i : Site n M) : Pol 2 (fun x => x.2 i^2-1) :=
    ((phase_momentum_polynomial i).pow 2).sub ((ParityPolynomial.const (E:=Ph) 1).pad)
  have a (u : Face M → Site n M) : Pol 2 (fun x => ∑ j, (x.2 (u j)^2-1)) :=
    ParityPolynomial.finset_sum univ (fun j _ => e (u j))
  simpa only [sigma,div_eq_mul_inv,mul_comm] using ((a left).sub (a right)).scale (2:ℝ)⁻¹

end
end SlabHeat3D
