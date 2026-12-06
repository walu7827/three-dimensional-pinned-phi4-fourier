import SlabHeat3D.SourceTestClock
import SlabHeat3D.SourceTrueRead
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open scoped SchwartzMap FourierTransform Matrix
variable {n M : ℕ} [NeZero M]
local notation "N" => Fin (n+1)
local notation "J" => SlabCoord (Site n M)
local notation "I" => Site n M
local notation "Ph" => Phase n M
local notation "Mat" => Matrix I I ℝ
local notation "Quad" => J → J → ℂ
local notation "TG" => Function.HasTemperateGrowth
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "unitSpring" => (by norm_num : (0:ℝ)≤1)
local notation "W" => hartreeEnergyRoot n M hν unitSpring he hs
local notation "G" => gibbs n M ν 1 ε

/-- R12 (106), evaluated on a given observable. Frequency zero here
just integrates the true source up to the finite time n r / ℓ. -/
def responseAtTest (ν ε ℓ : ℝ) (Q : Ph → ℂ) (r : ℝ) :=
  sourceRead ν 1 ε (n*r/ℓ) 0 Q

include hν he in
theorem prepared_source_time_test (hn : 0<n) {ℓ B : ℝ} (hl : 0<ℓ)
    {ψ : ℝ → ℂ} (ip : IntegrableOn ψ (Ioc 0 (ℓ*B))) (sp : tsupport ψ ⊆ Ioo 0 (ℓ*B))
    {Q : Ph → ℂ} (hq : TG Q) :
    let A := fun t => sourceTimeTest ℓ B ψ (t/n)*preparedSourcePair ν ε Q t
    let D := fun r => ψ r*responseAtTest ν ε ℓ Q r
    IntegrableOn A (Ioi 0) ∧ IntegrableOn D (Ioc 0 (ℓ*B)) ∧
      (∫ t in Ioi 0,A t)=∫ r in Ioc 0 (ℓ*B),D r := by
  intro A D
  let P := fun t => truePair ν 1 ε Q t/(slabVolume n M:ℂ)
  have m := temperate_complex_mem hν unitSpring he hq
  have c : Continuous P := (reversed_trace hν unitSpring he hn m 0).1.div_const _
  have np : 0<(n:ℝ) := by exact_mod_cast hn
  obtain ⟨i,j,e⟩ := source_test_clock hl np ip sp c
  have a : (fun t => sourceTimeTest ℓ B ψ (t/n)*P t)=ᵐ[volume.restrict (Ioi 0)] A := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact congrArg (_ * ·) (prepared_source_reversal hν he hn hq (le_of_lt ht)).symm
  have d : (fun r => ψ r*(∫ t in Ioc 0 (n*r/ℓ),P t))=ᵐ[volume.restrict (Ioc 0 (ℓ*B))] D := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have v : 0≤(n:ℝ)*r/ℓ := div_nonneg (mul_nonneg np.le hr.1.le) hl.le
    unfold D responseAtTest P
    rw [source_read_time hν unitSpring he hn 0 v m,intervalIntegral.integral_of_le v,
      integral_div]
    simp [portPhase]
  exact ⟨i.congr a,j.congr d,(integral_congr_ae a.symm).trans (e.trans (integral_congr_ae d))⟩

end
end SlabHeat3D
