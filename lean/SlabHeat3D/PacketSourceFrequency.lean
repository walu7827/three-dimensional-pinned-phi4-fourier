import SlabHeat3D.SourceWeight
import SlabHeat3D.PhysicalSourceFrequency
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
local notation "Quad" => J → J → ℂ
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4) (hn : 0<n)
local notation "oneSpring" => (zero_le_one : (0:ℝ)≤1)
local notation "W" => hartreeEnergyRoot n M hν oneSpring he hs
local notation "ρ" => referenceGibbs W
local notation "C" => hartreeProfile n M hν oneSpring he hs

/-- The unnormalised first clock in (112) is n times F_g of (111). -/
theorem packet_clock_scale (A : Quad) (L η : ℝ) (hn : 0<n) :
    energyAppellTensor W ρ (frequencyInput n M (Ioc 0 (L*n))
      (fun s => halfSlots (transportedHessian W A s)) η)=
      (n:ℂ) • energyAppellTensor W ρ (halfSlots (bulkHessian W A L (η/n))) := by
  have p : (n:ℂ)≠0 := by exact_mod_cast hn.ne'
  rw [frequency_half_slots]
  funext x
  simp only [energyAppellTensor,Pi.smul_apply,smul_eq_mul,mul_sum]
  refine sum_congr rfl fun a _ => ?_
  simp only [halfSlots,bulkHessian,integratedHessian,bulkTimeHessian,
    mul_left_comm (portPhase _ _) (n:ℂ)⁻¹,integral_const_mul]
  field_simp

include hn

/-- R13 (112), general test. The same Schwartz density is used for
every slab and the exterior n compensates exactly the 1/n in F_g. -/
theorem packet_source_frequency {ℓ L : ℝ} (hl : 0<ℓ) (hL : 0≤L)
    {ψ : ℝ → ℂ} (cp : ContDiff ℝ ∞ ψ) (sp : tsupport ψ ⊆ Ioo 0 (ℓ*L))
    (β : 𝓢(ℝ,ℂ)) (inv : ∀ a,0≤a → (∫ η,β η*portPhase η a)=sourceTimeTest ℓ L ψ a)
    (u : Fin (n+1) → ℂ) (g : PacketPoint → ℂ) :
    let Q := packetTest W u g
    let F := fun η => energyAppellTensor W ρ (halfSlots (bulkHessian W (packetHessian u g) L (η/n)))
    let r := fun η => β η*sourceFrequencyReturn W C ν ε (L*n) (η/n) (F η)
    Integrable r ∧ (∫ t in Ioi 0,sourceTimeTest ℓ L ψ (t/n)*
      (preparedSourcePair ν ε Q t-harmonicSourcePair ν ε W Q t))=(n:ℂ)*∫ η,r η := by
  intro Q F r
  let A : Quad := packetHessian u g
  have e : Q=energyAppellTensor W ρ (halfSlots A) := (harmonic_two_tensor hν oneSpring he hs A).symm
  have q : Q ∈ phasePolys n M 2 := e.symm ▸ wick_tensor_mem W ρ (halfSlots A)
  refine physical_source_frequency hν he hs hn hL measurableSet_Ioc (Subset.refl _) Ioc_subset_Ioi_self
    β.integrable (source_time_smooth ℓ L cp).continuous (fun _ => source_time_stop hl sp) inv q
    (K:=fun s => halfSlots (transportedHessian W A s))
    (half_input_integrable (fun i j => (transport_cont W A i j).integrableOn_Ioc)) ?_
    (F:=F) (by exact_mod_cast hn.ne' : (n:ℂ)≠0) (fun _ => wick_tensor_mem _ _ _)
    (fun η => packet_clock_scale hν he hs A L η hn)
  intro s h
  rw [e,harmonic_wick_transition hν oneSpring he hs h,transport_half_slots]

end
end SlabHeat3D
