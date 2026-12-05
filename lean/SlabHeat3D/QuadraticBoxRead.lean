import SlabHeat3D.HarmonicQuadraticInput
import SlabHeat3D.WickTimeAverage
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open scoped Interval ContDiff Matrix SchwartzMap
variable {n M k : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "Ph" => Phase n M
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4) (hn : 0<n)
local notation "oneSpring" => (zero_le_one : (0:ℝ)≤1)
local notation "W" => hartreeEnergyRoot n M hν oneSpring he hs
local notation "ρ" => referenceGibbs W
local notation "H" => harmonicTransition W

/-- The first harmonic time has integrable coefficients even for the
face half-line. This pays the joint absolute integrability needed for
inversion against either of the two remaining readings. -/
theorem quadratic_box_read {E : Type*} [MeasurableSpace E] {m : Measure E} [SFinite m]
    {S : Set ℝ} (ms : MeasurableSet S) (pos : S ⊆ Ioi 0)
    {b w : ℝ → ℂ} (ib : Integrable b)
    (inv : ∀ t,0≤t → (∫ η,b η*portPhase (η/n) t)=w t)
    {d : E → ℝ} (md : Measurable d) (pd : ∀ᵐ y ∂m,0≤d y)
    {Q : Ph → ℂ} {K : ℝ → ComplexSlots J 2}
    (ik : ∀ a,IntegrableOn (fun s => K s a) S)
    (eq : ∀ s,0≤s → H s Q=energyAppellTensor W ρ (K s))
    {F : ℝ → Ph → ℂ} {z : ℂ} (hf : ∀ η,F η ∈ phasePolys n M 2)
    (norm : ∀ η,energyAppellTensor W ρ (frequencyInput n M S K η)=z • F η)
    {R : E → (Ph → ℂ) → ℂ} (hr : ∀ y,ReadsPolys 2 (R y))
    (ir : ∀ f ∈ phasePolys n M 2,Integrable (fun y => R y f) m) :
    Integrable (fun η => b η*(z*∫ y,portPhase (η/n) (d y)*R y (F η) ∂m)) ∧
    (∫ s in S,∫ y,w (s+d y)*R y (H s Q) ∂m)=
      ∫ η,b η*(z*∫ y,portPhase (η/n) (d y)*R y (F η) ∂m) := by
  have p : ∀ᵐ s ∂volume.restrict S,0≤s :=
    (ae_restrict_mem ms).mono fun _ h => le_of_lt (pos h)
  have e := p.mono eq
  have i : Integrable (fun a : ℝ × E => R a.2 (H a.1 Q)) ((volume.restrict S).prod m) := by
    refine (integrable_finset_sum univ (fun j _ => (ik j).mul_prod
      (ir _ (wick_label_poly hν he hs j)))).congr ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae e] with a h
    rw [h,wick_read_sum hν he hs le_rfl (hr a.2)]
  have a (η) (y) : (∫ s in S,portPhase (η/n) s*R y (H s Q))=z*R y (F η) := by
    have q := (wick_time_average hν he hs le_rfl ik e (η/n)).2 _ (hr y)
    exact q.2.trans ((congrArg (R y) (norm η)).trans ((hr y).scale (hf η) z))
  have l := source_box_fourier (f:=fun s y => R y (H s Q)) (F:=fun η y => z*R y (F η))
    ib n inv p md pd i (fun η => Eventually.of_forall (a η))
  simpa only [mul_left_comm (portPhase _ _) z,integral_const_mul] using l

end
end SlabHeat3D
