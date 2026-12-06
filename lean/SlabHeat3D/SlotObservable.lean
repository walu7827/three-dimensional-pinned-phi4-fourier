import SlabHeat3D.EnergyInsertion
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

/-- The parameter d denotes the lower cutoff. The actual input has d+2 slots. -/
def slotObservable (U : Matrix I I ℝ) (a : SlotArray J (d+2)) : Q d :=
  ⟨π₁ d (v (energy_slots_degree U a).temperate),Submodule.starProjection_apply_mem _ _⟩

theorem slot_observable_sym (U : Matrix I I ℝ) (a : SlotArray J (d+2)) :
    slotObservable hν hg he U (slotSym a)=slotObservable hν hg he U a := by
  have e : v (energy_slots_degree U (slotSym a)).temperate=v (energy_slots_degree U a).temperate := by
    apply Lp.ext
    filter_upwards [(physical_trial_L2 hν hg he (energy_slots_degree U (slotSym a)).temperate).coeFn_toLp,
      (physical_trial_L2 hν hg he (energy_slots_degree U a).temperate).coeFn_toLp] with x u w
    unfold realTrial
    rw [u,w,energy_slots_sym]
  exact Subtype.ext (congrArg (π₁ d) e)

theorem slot_lower_correction (U : Matrix I I ℝ) (a : SlotArray J (d+2)) :
    ∃ b : Ph → ℝ, ∃ hb : Pol d b,
      v ((energy_slots_degree U a).sub hb.pad).temperate=(slotObservable hν hg he U a).val := by
  let p := energy_slots_degree U a
  have m : gibbsPolynomialCutoff hν hg he d (v p.temperate) ∈ gibbsPolynomialSpace hν hg he d :=
    Submodule.starProjection_apply_mem _ _
  obtain ⟨b,u⟩ := m
  have hb : Pol d b.val := b.property
  refine ⟨b.val,hb,?_⟩
  have e : π₁ d (v p.temperate)=v p.temperate-v hb.temperate := by
    change v hb.temperate=_ at u
    rw [u]
    exact gibbs_project_next_grade hν hg he p
  change v (p.sub hb.pad).temperate=π₁ d (v p.temperate)
  rw [e]
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (v p.temperate) (v hb.temperate),
    (physical_trial_L2 hν hg he (p.sub hb.pad).temperate).coeFn_toLp,
    (physical_trial_L2 hν hg he p.temperate).coeFn_toLp,
    (physical_trial_L2 hν hg he hb.temperate).coeFn_toLp] with x w l f g
  rw [w,Pi.sub_apply]
  unfold realTrial
  rw [l,f,g]

theorem slot_raw_upper (U A : Matrix I I ℝ) (h : A*U=1) (a : SlotArray J (d+2)) :
    π₁ (d+2) (v (physical_generator_degree ν g ε 0 (energy_slots_degree U a)).temperate)=
      ε • (slotObservable hν hg he U (slotRaise A a)).val := by
  have p := energy_slots_degree U a
  have b := physical_harmonic_generator_degree ν g 0 p
  have c := energy_slots_degree U (slotRaise A a)
  have l := physical_generator_degree ν g ε 0 p
  have e : v l.temperate=v b.temperate+ε • v c.temperate := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_add (v b.temperate) (ε • v c.temperate),
      Lp.coeFn_smul ε (v c.temperate),(physical_trial_L2 hν hg he l.temperate).coeFn_toLp,
      (physical_trial_L2 hν hg he b.temperate).coeFn_toLp,
      (physical_trial_L2 hν hg he c.temperate).coeFn_toLp] with x u w r s t
    rw [u,Pi.add_apply,w,Pi.smul_apply,smul_eq_mul]
    unfold realTrial
    rw [r,s,t,energy_generator_slots ν g ε U A h]
  have z : π₁ (d+2) (v b.temperate)=0 := gibbs_next_grade_kills_lower hν hg he b
  rw [e,map_add,z,zero_add,map_smul]
  rfl

theorem slot_projected_upper (hn : 0<n) (U A : Matrix I I ℝ) (h : A*U=1)
    (a : SlotArray J (d+2)) {p : Ph → ℝ} (hp : Pol (d+2) p)
    (e : v hp.temperate=(slotObservable hν hg he U a).val) :
    π₁ (d+2) (v (physical_trial_generator_temperate ν g ε 0 hp.temperate))=
      ε • (slotObservable hν hg he U (slotRaise A a)).val :=
  (raw_ascent_projection hν hg he hn (energy_slots_degree U a) hp e).trans
    (slot_raw_upper hν hg he U A h a)

end
end SlabHeat3D
