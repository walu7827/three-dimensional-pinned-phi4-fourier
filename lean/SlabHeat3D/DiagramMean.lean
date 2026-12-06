import SlabHeat3D.ShortTimeMean
import SlabHeat3D.FullTripleIntegral
import SlabHeat3D.WickReadClock
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter
open scoped Matrix ComplexConjugate Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {n M k : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "Ph" => Phase n M
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one he hs
local notation "H" => referenceGibbs U

/-- On a fixed board the time dependence is entirely in a finite
coefficient array. Integrate that array before applying any linear
read on the relevant polynomial space. -/
theorem finite_mean_read {κ : Type*} [Fintype κ] (c : κ → ℝ → ℂ)
    (hc : ∀ i,Continuous (c i)) (v : κ → Ph → ℂ)
    (hv : ∀ i,v i ∈ phasePolys n M k) (f : ℝ → Ph → ℂ)
    (e : ∀ t,0≤t → f t=∑ i,c i t • v i) {R : ℝ} (hR : 0≤R) :
    let m := fun x => timeMean R (fun t => f t x)
    m ∈ phasePolys n M k ∧
    ∀ r,ReadsPolys k r → ContinuousOn (fun t => r (f t)) (Ici 0) ∧
      r m=timeMean R (fun t => r (f t)) := by
  intro m
  have q : m=∑ i,timeMean R (c i) • v i := by
    funext x
    refine (timeMean_congr hR (g:=fun t => ∑ i,c i t*v i x) (fun t ht => ?_)).trans ?_
    · simp [e t ht,sum_apply]
    · simpa only [sum_apply,Pi.smul_apply,smul_eq_mul] using timeMean_sum R c hc (fun i => v i x)
  rw [q]
  refine ⟨Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (hv i)),fun r hr => ?_⟩
  have p (t) (ht : 0≤t) : r (f t)=∑ i,c i t*r (v i) := by rw [e t ht,hr.sum _ _ hv]
  constructor
  · have u : Continuous (fun t => ∑ i,c i t*r (v i)) :=
      continuous_finset_sum _ (fun i _ => (hc i).mul continuous_const)
    exact u.continuousOn.congr p
  · rw [hr.sum _ _ hv,timeMean_congr hR p,timeMean_sum R c hc]

variable {ι : Type*} [Fintype ι] (a : ι → DiagramShape) (X : ∀ i,(a i).Input n M)
local notation "K₀" => univ.sup (fun i => DiagramShape.degree (a i))
local notation "F" => diagramSum a X U

/-- Different diagram summands may have different degrees. The index
below keeps each summand's own labelled coordinates. -/
theorem diagram_mean_read {R : ℝ} (hR : 0≤R) :
    harmonicMean U R F ∈ phasePolys n M K₀ ∧
    ∀ r,ReadsPolys K₀ r → ContinuousOn (fun t => r (harmonicTransition U t F)) (Ici 0) ∧
      r (harmonicMean U R F)=timeMean R (fun t => r (harmonicTransition U t F)) := by
  classical
  let κ := Σ i,Fin (a i).degree → J
  let K := fun i => ((X i).right (complexChart U⁻¹)).tensor
  let c := fun j : κ => fun t => propagateSlots U t (K j.1) j.2
  let v := fun j : κ => fun x => (energyAppell U H j.2 x:ℂ)
  apply finite_mean_read c (fun j => propagate_continuous U _ _) v _
    (fun t => harmonicTransition U t F) _ hR
  · intro j
    exact phase_polys_mono (le_sup (f:=fun i => (a i).degree) (mem_univ j.1))
      (wick_label_poly hν he hs j.2)
  · intro t ht
    change harmonicTransition U t F=_
    rw [sum_transition hν he hs a X ht]
    funext x
    simp only [sum_apply,Pi.smul_apply,smul_eq_mul]
    unfold κ
    rw [Fintype.sum_sigma]
    apply sum_congr rfl
    intro i _
    rw [diagram_inverse_chart hν he hs (X i),harmonic_wick_transition hν zero_le_one he hs ht]
    exact sum_congr rfl fun _ _ => mul_comm _ _

end
end SlabHeat3D.EulerSum
