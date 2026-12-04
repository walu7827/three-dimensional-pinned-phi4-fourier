import SlabHeat3D.DrivenField
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open ProbabilityTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "P" => LagPoint n M

def forwardPoint (a : P) : P := (max a.1 0,a.2)
def forwardPart (x : P → ℝ) (a : P) := x (forwardPoint a)

omit [NeZero M] in
theorem forward_fixed {a : P} (h : 0≤a.1) : forwardPoint a=a :=
  Prod.ext (max_eq_left h) rfl

omit [NeZero M] in
theorem forward_measurable : Measurable (forwardPart (n:=n) (M:=M)) :=
  measurable_pi_lambda _ fun _ => measurable_pi_apply _

variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg he hs
local notation "Λ" => lagFieldLaw (n := n) (M := M) hν hg he hs
local notation "C₀" => hartreeProfile n M hν hg he hs

/-- Equality of the entire forward cylinder laws. A negative time
argument on either side reads time zero and conveys no past data. -/
theorem forward_law : MeasurePreserving (fun w => forwardPart (driveField U w))
    (driveLaw n M) ((Λ).map forwardPart) := by
  have m : Measurable (fun w => forwardPart (driveField U w)) :=
    measurable_pi_lambda _ fun a =>
      (drive_block U (fun _ : Unit => forwardPoint a) (fun _ => le_max_right _ _)).meas ()
  refine ⟨m,?_⟩
  let ν' := (Λ).map forwardPart
  let F := fun s : Finset P => ν'.map s.restrict
  have p : IsProjectiveLimit (α:=fun _ : P => ℝ) ν' F := fun _ => rfl
  have q : IsProjectiveLimit (α:=fun _ : P => ℝ)
      ((driveLaw n M).map (fun w => forwardPart (driveField U w))) F := by
    intro s
    unfold F ν'
    rw [Measure.map_map s.measurable_restrict m,Measure.map_map s.measurable_restrict forward_measurable]
    exact drive_finite_law hν hg he hs (fun i : s => forwardPoint i.val) (fun _ => le_max_right _ _)
  haveI : ∀ s, IsFiniteMeasure (F s) := fun s => by unfold F ν'; infer_instance
  exact q.unique p

theorem drive_four (a b c d : P) (ha : 0≤a.1) (hb : 0≤b.1) (hc : 0≤c.1) (hd : 0≤d.1) :
    let f := centeredFour (fun p : P => C₀ p.2) a b c d
    Integrable (fun w => f (driveField U w)) (driveLaw n M) ∧
      (∫ w, f (driveField U w) ∂driveLaw n M)=fieldKernel hν hg he hs a b c d := by
  intro f
  have m : Measurable f := by unfold f centeredFour; fun_prop
  have e (x : P → ℝ) : f (forwardPart x)=f x := by
    simp only [f,centeredFour,forwardPart,forward_fixed ha,forward_fixed hb,forward_fixed hc,forward_fixed hd]
  have i : Integrable f ((Λ).map forwardPart) := by
    rw [integrable_map_measure m.aestronglyMeasurable forward_measurable.aemeasurable]
    simpa only [Function.comp_def,e] using
      (show Integrable f Λ from (field_four hν hg he hs a b c d).1)
  have k := sample_integral (forward_law (n:=n) (M:=M) hν hg he hs) i
  rw [integral_map forward_measurable.aemeasurable m.aestronglyMeasurable] at k
  simp only [e] at k
  exact k


end
end SlabHeat3D
