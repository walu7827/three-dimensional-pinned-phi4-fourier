import SlabHeat3D.SlotTower
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open ProbabilityTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory
variable {n M k : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "E" => SlotLevel n M k
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
local notation "N" => (n:ℝ)
local notation "Y" => complexObservable hν hg he
local notation "Hi" => layerUp hν hg he
local notation "tower" => slotTower hν hg he
local notation "Lo" => layerDown hν hg he
local notation "Mid" => layerSame hν hg he
local notation "Λ" => slabRead (n:=n) (M:=M) ν g ε

/-- R24 (221) for the energy coefficient system. The within-level
operator D includes damping. No change of basis for D is assumed. -/
theorem energy_slot_identity (hn : 0<n) {B : ℝ} (hb : 0≤B) (m : ℕ) (U A : Matrix I I ℝ)
    (D : ∀ i, E i →L[ℝ] E i) (f : ℝ → E 0) (hf : Continuous f)
    (h : A*U=1) :
    let z := tower B U A D f hf
    let a := fun i t => Y U (D i (slotState A ε D f i t))
    0=Λ B (fun t => Y U (f t))-N • Λ B (Lo (z 0))+
      (∑ i ∈ Finset.range m, Λ B (a i-N • Mid (z i)-N • Lo (z (i+1))))+
      Λ B (a m-N • Mid (z m))-
      (N*ε) • Λ B (fun t => Y U (complexRaise A (slotState A ε D f m t))) := by
  let z := tower B U A D f hf
  let a := fun i t => Y U (D i (slotState A ε D f i t))
  have cf : ContinuousOn (fun t => Y U (f t)) (Icc 0 B) :=
    (energy_curve_cont (k:=k) hν hg he U hf).continuousOn
  have ca (i : ℕ) : ContinuousOn (a i) (Icc 0 B) :=
    (energy_curve_cont (k:=k+i) hν hg he U
      ((D i).continuous.comp (slot_state_cont A ε D f hf i))).continuousOn
  have e := finite_layer_identity hν hg he hn hb m z _ a cf (fun i _ => ca i)
    (fun t _ => slot_tower_derivative hν hg he B U A D f hf 0 t)
    (fun i _ t _ => slot_tower_step hν hg he hn B U A D f hf h i t)
  have q : Hi (z m)=ε • (fun t => Y U (complexRaise A (slotState A ε D f m t))) :=
    funext (slot_tower_rise hν hg he hn B U A D f hf h m)
  rw [q,slab_read_smul hν hg he hn,smul_smul] at e
  exact e

/-- The original interacting Hartree chart supplies the exact inverse. -/
theorem physical_slot_identity (hn : 0<n) (hs : 3*ε<ν^4) {B : ℝ} (hb : 0≤B) (m : ℕ)
    (D : ∀ i, E i →L[ℝ] E i) (f : ℝ → E 0) (hf : Continuous f) :
    let U := hartreeEnergyRoot n M hν hg he hs
    let A := U⁻¹
    let z := tower B U A D f hf
    let a := fun i t => Y U (D i (slotState A ε D f i t))
    0=Λ B (fun t => Y U (f t))-N • Λ B (Lo (z 0))+
      (∑ i ∈ Finset.range m, Λ B (a i-N • Mid (z i)-N • Lo (z (i+1))))+
      Λ B (a m-N • Mid (z m))-
      (N*ε) • Λ B (fun t => Y U (complexRaise A (slotState A ε D f m t))) :=
  energy_slot_identity hν hg he hn hb m _ _ D f hf (physical_energy_root_inverse hν hg he hs).1

end
end SlabHeat3D
