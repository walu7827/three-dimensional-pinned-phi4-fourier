import SlabHeat3D.SourceBoxFourier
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

/-- A polynomial time integral tested against all linear readings on
the same finite degree space, including point evaluation. -/
def PolynomialAverage (d : ℕ) (m : Measure ℝ) (w : ℝ → ℂ)
    (f : ℝ → Ph → ℂ) (p : Ph → ℂ) : Prop :=
  p ∈ phasePolys n M d ∧ ∀ R,ReadsPolys d R →
    Integrable (fun t => w t*R (f t)) m ∧ (∫ t,w t*R (f t) ∂m)=R p

theorem wick_read_sum {d : ℕ} (hd : d≤k) {R : (Ph → ℂ) → ℂ} (hr : ReadsPolys k R)
    (K : ComplexSlots J d) :
    R (energyAppellTensor W ρ K)=∑ a,K a*R (fun x => (energyAppell W ρ a x:ℂ)) := by
  have e : energyAppellTensor W ρ K=∑ a,K a • (fun x => (energyAppell W ρ a x:ℂ)) := by
    funext x
    simp only [energyAppellTensor,sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm]
  rw [e]
  exact hr.sum _ _ (fun a => phase_polys_mono hd (wick_label_poly hν he hs a))

theorem clock_phase_integrable {m : Measure ℝ} {f : ℝ → ℂ} (i : Integrable f m) (ξ : ℝ) :
    Integrable (fun s => portPhase ξ s*f s) m :=
  i.bdd_mul (phase_cont ξ).aestronglyMeasurable (Eventually.of_forall fun _ => (port_phase_unit _ _).le)

theorem wick_time_average {d : ℕ} (hd : d≤k) {m : Measure ℝ} {K : ℝ → ComplexSlots J d}
    (i : ∀ a,Integrable (fun s => K s a) m) {f : ℝ → Ph → ℂ}
    (e : ∀ᵐ s ∂m,f s=energyAppellTensor W ρ (K s)) (ξ : ℝ) :
    PolynomialAverage k m (portPhase ξ) f
      (energyAppellTensor W ρ (fun a => ∫ s,portPhase ξ s*K s a ∂m)) := by
  refine ⟨phase_polys_mono hd (wick_tensor_mem _ _ _),?_⟩
  intro R hr
  let z := fun a : Fin d → J => R (fun x => (energyAppell W ρ a x:ℂ))
  have j (a) : Integrable (fun s => portPhase ξ s*K s a*z a) m :=
    (clock_phase_integrable (i a) ξ).mul_const _
  have q : (fun s => portPhase ξ s*R (f s))=ᵐ[m] fun s => ∑ a,portPhase ξ s*K s a*z a := by
    filter_upwards [e] with s h
    rw [h,wick_read_sum hν he hs hd hr,mul_sum]
    simp only [mul_assoc,z]
  refine ⟨(integrable_finset_sum _ (fun a _ => j a)).congr q.symm,?_⟩
  rw [integral_congr_ae q,integral_finset_sum _ (fun a _ => j a),wick_read_sum hν he hs hd hr]
  exact sum_congr rfl fun _ _ => integral_mul_const _ _

end
end SlabHeat3D
