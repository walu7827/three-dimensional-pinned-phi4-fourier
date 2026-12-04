import SlabHeat3D.SlotDescent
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
local notation "π₁" => gibbsGradeProjection (n:=n) (M:=M) hν hg he
local notation "Q" => gibbsNextGrade (n:=n) (M:=M) hν hg he
local notation "v" => realTrial hν hg he

local notation "O" => slotObservable hν hg he

/-- Exact squared error on the left of (176), allowing any proposed
same-degree coefficient array. The two costs are in the interacting norm. -/
theorem slot_residual_square (hn : 0<n) (U A : Matrix I I ℝ) (h : A*U=1)
    (a c : SlotArray J (d+4)) {p : Ph → ℝ} (hp : Pol (d+4) p)
    (e : v hp.temperate=(O U a).val) :
    let w := v (physical_trial_generator_temperate ν g ε 0 hp.temperate)
    ‖w-(O U c).val-ε • (O U (slotRaise A a)).val‖^2=
      ‖π₁ d w‖^2+‖π₁ (d+2) w-(O U c).val‖^2 := by
  intro w
  have m : v hp.temperate ∈ Q (d+2) := by rw [e]; exact (O U a).property
  have s : w=π₁ d w+π₁ (d+2) w+π₁ (d+4) w :=
    three_grade_split hν hg he (real_trial_mem hν hg he (physical_generator_degree ν g ε 0 hp))
      (generator_no_deep_return hν hg he hn hp m)
  have u : π₁ (d+4) w=ε • (O U (slotRaise A a)).val :=
    slot_projected_upper hν hg he hn U A h a hp e
  have l : π₁ d w ∈ Q d := Submodule.starProjection_apply_mem _ _
  have r : π₁ (d+2) w-(O U c).val ∈ Q (d+2) :=
    (Q (d+2)).sub_mem (Submodule.starProjection_apply_mem _ _) (O U c).property
  have o := Submodule.inner_right_of_mem_orthogonal l.1 r.2
  have t : w-(O U c).val-ε • (O U (slotRaise A a)).val=
      π₁ d w+(π₁ (d+2) w-(O U c).val) := by
    rw [←u]
    conv_lhs => lhs; lhs; rw [s]
    abel
  rw [t,←real_inner_self_eq_norm_sq,inner_add_left,inner_add_right,inner_add_right,
    o,Submodule.inner_left_of_mem_orthogonal l.1 r.2,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,
    add_zero,zero_add]

end
end SlabHeat3D
