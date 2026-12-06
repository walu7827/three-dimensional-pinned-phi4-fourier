import SlabHeat3D.SourceReadTime
import SlabHeat3D.ReversedEndpoints
import SlabHeat3D.PacketMirrorTest
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open scoped Matrix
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

theorem packet_test_growth (V : Mat) (u : N → ℂ) (f : PacketPoint → ℂ) :
    TG (packetTest V u f) := by
  unfold packetTest wickTwo
  apply (Function.HasTemperateGrowth.const _).mul
  apply Function.HasTemperateGrowth.sum; intro i _
  apply Function.HasTemperateGrowth.sum; intro j _
  have a (k : J) : TG (fun x => (energyChart V x k:ℂ)) :=
    Complex.ofRealCLM.hasTemperateGrowth.comp (energyLeg V k).hasTemperateGrowth
  exact (Function.HasTemperateGrowth.const _).mul (((a i).mul (a j)).sub
    (Function.HasTemperateGrowth.const _))

/-- [P_t Q, σ] as a two-time observation on the original path. -/
def preparedSourcePair (ν ε : ℝ) (Q : Ph → ℂ) (t : ℝ) :=
  (∫ z : PreparedSample n M,(sigma z.1.2:ℂ)*Q (microPath ν 1 ε 0 z t)
    ∂preparedLaw n M ν 1 ε)/(slabVolume n M:ℂ)

include hν he in
theorem prepared_source_reversal (hn : 0<n) {Q : Ph → ℂ} (hq : TG Q)
    {t : ℝ} (ht : 0≤t) :
    preparedSourcePair ν ε Q t=truePair ν 1 ε Q t/(slabVolume n M:ℂ) := by
  letI := gibbs_probability (n:=n) (M:=M) hν unitSpring he
  let v := fun p : Ph × Ph => (sigma p.2.2:ℂ)*Q (momentumReverse p.1)
  have mv : Measurable v :=
    (Complex.continuous_ofReal.measurable.comp
      (sigma_phase_continuous.measurable.comp measurable_snd)).mul
        ((hq.1.continuous.measurable.comp (momentumReverse_gibbs ν 1 ε).measurable).comp measurable_fst)
  have e := ((reverse_endpoints (M:=M) hν unitSpring he hn ht).comp mv).integral_eq
  have j (x : Ph) : momentumReverse (momentumReverse x)=x := by simp [momentumReverse]
  simp only [Function.comp_def,v,reversed_source_even,j] at e
  have b := (temperate_complex_mem hν unitSpring he hq).comp_measurePreserving
    (momentumReverse_gibbs ν 1 ε)
  have i : Integrable (fun z : PreparedSample n M =>
      (equilibriumSourceAt ν 1 ε t z:ℂ)*Q (momentumReverse z.1)) (preparedLaw n M ν 1 ε) :=
    (equilibrium_source_memLp hν unitSpring he hn t).ofReal.integrable_mul
      (b.comp_measurePreserving measurePreserving_fst)
  unfold preparedSourcePair
  rw [←e]
  congr 1
  refine (integral_prod _ i).trans ?_
  simp only [integral_mul_const,integral_complex_ofReal]
  rfl

end
end SlabHeat3D
