import SlabHeat3D.HarmonicQuadraticInput
import SlabHeat3D.PhysicalTimeBoxes
import SlabHeat3D.SourceFrequencyBrackets
import SlabHeat3D.SourceFrequencySum
import SlabHeat3D.QuadraticBoxRead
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
local notation "C" => hartreeProfile n M hν oneSpring he hs
local notation "H" => harmonicTransition W
local notation "V" => (slabVolume n M:ℂ)
local notation "μ" => (fun T : ℝ => volume.restrict (Ioc 0 T))
local notation "R₁" => firstSourceClock W C ν ε
local notation "R₂" => secondSourceClock W C ν ε

/-- The expression inside braces in R13 (112), with ξ already scaled. -/
def sourceFrequencyReturn (A : Matrix (Site n M) (Site n M) ℝ) (c : Field n M)
    (ν ε T ξ : ℝ) (F : Ph → ℂ) :=
  (ε:ℂ)*(∫ u in 0..T,portPhase ξ u*harmonicSourcePair ν ε A (hartreePerturbation c F) u)+
  (ε:ℂ)^2*sourceRead ν 1 ε T ξ (duhamelForce A c T ξ F)

include hn

theorem physical_source_frequency {L : ℝ} (hl : 0≤L) {S : Set ℝ}
    (ms : MeasurableSet S) (sub : Ioc 0 (L*n) ⊆ S) (pos : S ⊆ Ioi 0)
    {b w : ℝ → ℂ} (ib : Integrable b) (cw : Continuous w)
    (stop : ∀ a,L≤a → w a=0)
    (inv : ∀ a,0≤a → (∫ η,b η*portPhase η a)=w a)
    {Q : Ph → ℂ} (hq : Q ∈ phasePolys n M 2) {K : ℝ → ComplexSlots J 2}
    (ik : ∀ a,IntegrableOn (fun s => K s a) S)
    (eq : ∀ s,0≤s → H s Q=energyAppellTensor W ρ (K s))
    {F : ℝ → Ph → ℂ} {z : ℂ} (hz : z≠0) (hf : ∀ η,F η ∈ phasePolys n M 2)
    (norm : ∀ η,energyAppellTensor W ρ (frequencyInput n M S K η)=z • F η) :
    Integrable (fun η => b η*sourceFrequencyReturn W C ν ε (L*n) (η/n) (F η)) ∧
    (∫ t in Ioi 0,w (t/n)*(preparedSourcePair ν ε Q t-harmonicSourcePair ν ε W Q t))=
      z*∫ η,b η*sourceFrequencyReturn W C ν ε (L*n) (η/n) (F η) := by
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have ht := mul_nonneg hl hn'.le
  have v (t : ℝ) (h : 0≤t) : (∫ η,b η*portPhase (η/n) t)=w (t/n) := by
    rw [←inv _ (div_nonneg h hn'.le)]
    simp only [portPhase,div_mul_eq_mul_div,mul_div_assoc]
  have a : ∀ᵐ u ∂μ (L*n),0≤u :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ h => h.1.le
  have p : ∀ᵐ y ∂(μ (L*n)).prod (μ (L*n)),0≤y.1+y.2 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae a,
      Measure.quasiMeasurePreserving_snd.ae a] with y u v'
    exact add_nonneg u v'
  obtain ⟨i,e⟩ := quadratic_box_read hν he hs ms pos ib v (d:=id) measurable_id a ik eq hf norm
    (R:=R₁) (first_clock_reads hν he hs hn)
    (fun _ h => (first_clock_cont hν he hs hn h).integrableOn_Ioc)
  obtain ⟨j,q⟩ := quadratic_box_read hν he hs ms pos ib v (measurable_fst.add measurable_snd)
    p ik eq hf norm (R:=fun y => R₂ y.1 y.2) (fun _ => second_clock_reads hν he hs hn _ _)
    (fun _ h => clock_square_integrable (second_clock_cont hν he hs hn h) _)
  have r := source_frequency_sum hz V (ε:ℂ) i j
    (fun η => first_frequency_bracket hν he hs ht (η/n) (F η))
    (fun η => second_frequency_bracket hν he hs hn ht (η/n) (hf η))
  refine ⟨r.1,?_⟩
  rw [physical_time_boxes hν he hs hn ht ms sub pos (w:=fun t => w (t/n))
    (cw.comp (continuous_id.div_const _)) (fun t h => stop _ ((le_div_iff₀ hn').mpr h)) hq]
  exact (congrArg₂ (fun x y => ((ε:ℂ)*x+(ε:ℂ)^2*y)/V) e q).trans r.2

end
end SlabHeat3D
