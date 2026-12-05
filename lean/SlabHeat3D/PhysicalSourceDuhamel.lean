import SlabHeat3D.DoubleSourceClock
import SlabHeat3D.SourceHarmonicRead
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open scoped Matrix ContDiff Interval
variable {n M k : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "Ph" => Phase n M
local notation "Quad" => J → J → ℂ
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "unitSpring" => (zero_le_one : (0:ℝ)≤1)
local notation "W" => hartreeEnergyRoot n M hν unitSpring he hs
local notation "C" => hartreeProfile n M hν unitSpring he hs
local notation "P" => truePair (n:=n) (M:=M) ν 1 ε
local notation "B" => hartreePerturbation C

local notation "H" => harmonicTransition W

/-- Zero remaining time in the reversed source bracket, in the original
interacting Gibbs law and with the R8 volume division. -/
theorem harmonic_source_zero_time (Q : Ph → ℂ) (t : ℝ) :
    harmonicSourcePair ν ε W Q t=P (H t Q) 0/(slabVolume n M:ℂ) := by
  have h := momentumReverse_gibbs (n:=n) (M:=M) ν 1 ε
  have inv : Function.Involutive (momentumReverse (n:=n) (M:=M)) :=
    fun x => by simp [momentumReverse]
  let e : Ph ≃ᵐ Ph := ⟨⟨momentumReverse,momentumReverse,inv,inv⟩,h.measurable,h.measurable⟩
  have m : MeasurableEmbedding (momentumReverse (n:=n) (M:=M)) := e.measurableEmbedding
  have r := h.integral_comp m (fun x => H t Q x*(sigma (momentumReverse x).2:ℂ))
  simp only [inv _] at r
  rw [harmonicSourcePair,truePair,true_source_zero hν unitSpring he,←r]
  rw [Complex.real_smul,Complex.ofReal_div,Complex.ofReal_one,one_div,div_eq_mul_inv]
  rw [mul_comm]
  congr 1
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ => mul_comm _ _)

/-- Both inputs of R13 (112) use exactly this fixed-slab identity.
The second integrand still pairs against the true source at t-s-u. -/
theorem physical_source_duhamel (hn : 0<n) {Q : Ph → ℂ}
    (hq : Q=(fun x => (sigma x.2:ℂ)) ∨
      ∃ u : Fin (n+1) → ℂ,∃ g : PacketPoint → ℂ,Q=packetTest W u g)
    {t : ℝ} (ht : 0≤t) :
    preparedSourcePair ν ε Q t-harmonicSourcePair ν ε W Q t=
      ((ε:ℂ)*(∫ s in 0..t,P (H (t-s) (B (H s Q))) 0)+
       (ε:ℂ)^2*∫ s in 0..t,∫ u in 0..t-s,P (B (H u (B (H s Q)))) (t-s-u))/
        (slabVolume n M:ℂ) := by
  have w (A : Quad) : (fun x => wickTwo A (energyChart W x)) ∈ phasePolys n M 2 := by
    rw [←harmonic_two_tensor hν unitSpring he hs]
    exact wick_tensor_mem _ _ _
  have p : Q ∈ phasePolys n M 2 := by
    rcases hq with rfl | ⟨u,g,rfl⟩
    · simpa only [face_initial_sigma] using w faceInitial
    · exact w (packetHessian u g)
  rw [prepared_source_reversal hν he hn (phase_polys_growth p) ht,
    harmonic_source_zero_time hν he hs,←sub_div,double_source_clock hν he hs hn p ht]

end
end SlabHeat3D
