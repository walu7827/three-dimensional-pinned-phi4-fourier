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
local notation "Q" => gibbsNextGrade (n:=n) (M:=M) hν hg he
local notation "v" => realTrial hν hg he

theorem even_cutoff_pad {i k : ℕ} (h : i≤k) {f : Ph → ℝ} (p : Pol (2*i) f) :
    Pol (2*k) f := by
  induction k, h using Nat.le_induction with
  | base => exact p
  | succ k _ ih => rw [Nat.mul_succ]; exact ih.pad

theorem even_grade_lower_pair {k j : ℕ} {p f : Ph → ℝ} (hp : Pol (2*k+2) p)
    (m : v hp.temperate ∈ Q (2*k)) (h : j<2*k+2) (hf : Pol j f) :
    (∫ x, f x*p x ∂G)=0 := by
  by_cases a : j=2*(j/2)
  · have t : Pol (2*(j/2)) f := by rw [←a]; exact hf
    exact (real_trial_orthogonal hν hg he hp.temperate).mp m.2 f
      (even_cutoff_pad (i:=j/2) (by omega) t)
  · have t : Pol (2*(j/2)+1) f := by rw [show 2*(j/2)+1=j by omega]; exact hf
    have s : Pol (2*(k+1)) p := by rw [Nat.mul_succ]; exact hp
    simp_rw [mul_comm (f _) (p _)]
    exact physical_gibbs_even_odd_orthogonal ν g ε s t

theorem energy_observable_realization {k : ℕ} (U : Matrix I I ℝ) (a : SlotArray J (2*k+2)) :
    ∃ b : Ph → ℝ, ∃ hb : Pol (2*k) b,
      v ((energy_slots_degree U a).sub hb.pad).temperate=(slotObservable hν hg he U a).val ∧
      ∀ j<2*k+2, ∀ f, Pol j f → (∫ x, f x*(energySlots U a x-b x) ∂G)=0 := by
  obtain ⟨b,hb,e⟩ := slot_lower_correction hν hg he U a
  refine ⟨b,hb,e,?_⟩
  have m : v ((energy_slots_degree U a).sub hb.pad).temperate ∈ Q (2*k) := by
    rw [e]
    exact (slotObservable hν hg he U a).property
  exact fun _ h _ hf => even_grade_lower_pair hν hg he ((energy_slots_degree U a).sub hb.pad) m h hf

end
end SlabHeat3D
