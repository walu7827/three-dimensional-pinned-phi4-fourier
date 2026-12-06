import SlabHeat3D.ForceBulkDrift
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open scoped Interval ContDiff FourierTransform
open scoped Matrix
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "I" => Site n M
local notation "Ph" => Phase n M
local notation "Quad" => J → J → ℂ
local notation "TG" => Function.HasTemperateGrowth
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4) (hn : 0<n)
local notation "unitSpring" => (zero_le_one : (0:ℝ)≤1)
local notation "W" => hartreeEnergyRoot n M hν unitSpring he hs
local notation "ρ" => referenceGibbs W
local notation "G" => gibbs n M ν 1 ε
local notation "C" => hartreeProfile n M hν unitSpring he hs
local notation "H" => harmonicTransition W
local notation "Root" => Matrix I I ℝ
local notation "qrow" => (fun i : I => energyTestRow W (siteTestRow i))
local notation "prow" => (fun i : I => (Pi.single (Sum.inr i) 1 : J → ℝ))

/-- R13 §3, x_i(s) computed under the harmonic law. The Wick
subtraction is the self-consistent variance at this very site. -/
theorem force_position_read (A : Quad) (i : I) {s : ℝ} (hs' : 0≤s) :
    (∫ x : Ph,((x.1 i^2-C i:ℝ):ℂ)*
      H s (energyAppellTensor W ρ (halfSlots A)) x ∂ρ)=
      forcePair (transportedHessian W A s) (qrow i) (qrow i) := by
  rw [harmonic_wick_transition hν unitSpring he hs hs',transport_half_slots,
    harmonic_two_tensor hν unitSpring he hs]
  let v := qrow i
  let D := transportedHessian W A s
  let f := fun x => chartRead W v x*chartRead W v x-v ⬝ᵥ v
  have m : TG f := ((chartRead W v).hasTemperateGrowth.mul
    (chartRead W v).hasTemperateGrowth).sub (Function.HasTemperateGrowth.const _)
  have j (a b : J) : Integrable (fun x => D a b*((f x*centeredEntry W a b x:ℝ):ℂ)) ρ :=
    (harmonic_integrable hν unitSpring he hs
      (m.mul (entry_step hν he hs v a b).growth)).ofReal.const_mul _
  have e (x : Ph) : ((x.1 i^2-C i:ℝ):ℂ)*wickTwo D (energyChart W x)=
      (1/2:ℂ)*∑ a,∑ b,D a b*((f x*centeredEntry W a b x:ℝ):ℂ) := by
    have p : x.1 i^2-C i=f x := by
      simp only [f,v,site_read hν he hs,site_record_variance hν he hs,pow_two]
    rw [p,wickTwo,mul_left_comm]
    congr 1
    simp only [mul_sum]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by
      by_cases h : a=b <;> simp [centeredEntry,h] <;> ring
  change (∫ x : Ph,((x.1 i^2-C i:ℝ):ℂ)*wickTwo D (energyChart W x) ∂ρ)=forcePair D v v
  simp_rw [e]
  rw [integral_const_mul,integral_finset_sum _ (fun a _ =>
    integrable_finset_sum _ (fun b _ => j a b))]
  simp only [forcePair,cPair,mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [integral_finset_sum _ (fun b _ => j a b),mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [integral_const_mul,integral_complex_ofReal]
  have q : (∫ x,f x*centeredEntry W a b x ∂ρ)=v a*v b+v b*v a :=
    centered_entry_pair hν he hs v v a b
  rw [q]
  push_cast
  ring

end
end SlabHeat3D
