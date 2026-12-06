import SlabHeat3D.ReturnFirstProjection
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open scoped Interval ContDiff
open scoped Matrix
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "I" => Site n M
local notation "Ph" => Phase n M
local notation "Quad" => J → J → ℂ
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4) (hn : 0<n)
local notation "unitSpring" => (zero_le_one : (0:ℝ)≤1)
local notation "W" => hartreeEnergyRoot n M hν unitSpring he hs
local notation "ρ" => referenceGibbs W
local notation "C" => hartreeProfile n M hν unitSpring he hs
local notation "Root" => Matrix I I ℝ
open ProbabilityTheory

/-- The outer perturbation in (110), acting on either part of BF. -/
def returnClock (U : Root) (c : Field n M) (T ξ : ℝ) (f : Ph → ℂ) (x : Ph) :=
  ∫ t in Ioc 0 T,portPhase ξ t*hartreePerturbation c (harmonicTransition U t f) x

theorem return_clock_add (T ξ : ℝ) {f g : Ph → ℂ}
    (a : f ∈ phasePolys n M 4) (b : g ∈ phasePolys n M 4) :
    returnClock W C T ξ (f+g)=returnClock W C T ξ f+returnClock W C T ξ g := by
  obtain ⟨_,_,i⟩ := harmonic_time_average hν he hs T ξ a
  obtain ⟨_,_,j⟩ := harmonic_time_average hν he hs T ξ b
  funext x
  have r : ReadsPolys 6 (fun p : Ph → ℂ => p x) := ⟨fun _ _ => rfl,fun _ _ => rfl⟩
  have s := r.force (k:=4) C
  apply Eq.trans _ (integral_add (i _ s).1 (j _ s).1)
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [(s.harmonic hν he hs ht.1.le).add a b,mul_add]

def returnHessian (U : Root) (A : Quad) (T ξ : ℝ) :=
  integratedHessian (Ioc 0 T) (transportedHessian U A) ξ

theorem return_hessian_sym {A : Quad} (sym : ∀ a b,A a b=A b a) (U : Root) (T ξ : ℝ) :
    ∀ a b,returnHessian U A T ξ a b=returnHessian U A T ξ b a :=
  integrated_symmetric (transport_symmetric sym U) _ _

theorem return_clock_two (T ξ : ℝ) (A : Quad) :
    returnClock W C T ξ (energyAppellTensor W ρ (halfSlots A))=
      hartreePerturbation C (energyAppellTensor W ρ (halfSlots (returnHessian W A T ξ))) := by
  obtain ⟨p,_,h⟩ := harmonic_time_average hν he hs T ξ (wick_tensor_mem W ρ (halfSlots A))
  have i (a b : J) : IntegrableOn (fun t => transportedHessian W A t a b) (Ioc 0 T) :=
    (transport_cont W A a b).integrableOn_Ioc
  have eqn : energyAppellTensor W ρ (halfSlots (returnHessian W A T ξ))=p := by
    funext x
    have r : ReadsPolys 2 (fun f : Ph → ℂ => f x) := ⟨fun _ _ => rfl,fun _ _ => rfl⟩
    rw [←(h _ r).2,harmonic_two_tensor hν unitSpring he hs,
      harmonic_two_tensor hν unitSpring he hs]
    change wickTwo (returnHessian W A T ξ) (energyChart W x)=_
    rw [returnHessian,integrated_wick i]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [harmonic_two_transition hν unitSpring he hs ht.1.le]
  rw [eqn]
  funext x
  have r : ReadsPolys 4 (fun f : Ph → ℂ => f x) := ⟨fun _ _ => rfl,fun _ _ => rfl⟩
  exact (h _ (r.force (k:=2) C)).2

end
end SlabHeat3D
