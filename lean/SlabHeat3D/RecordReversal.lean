import SlabHeat3D.StationaryWickPair
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
open Matrix
open scoped Matrix MatrixOrder
variable {n : ℕ}
local notation "N" => Fin (n+1)
variable {M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "I" => Site n M
local notation "oneSpring" => (by norm_num : (0:ℝ)≤1)
local notation "Mat" => Matrix J J ℂ
local notation "RM" => Matrix J J ℝ
local notation "Root" => Matrix I I ℝ
local notation "V" => slabVolume n M
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν oneSpring he hs
local notation "K" => physicalHartree n M hν oneSpring he hs
local notation "Ph" => Phase n M
local notation "ρ" => referenceGibbs U
local notation "vH" => hartreeProfile n M hν oneSpring he hs
open ProbabilityTheory
local notation "Ω" => PreparedSample n M
local notation "law" => Measure.prod ρ (bathLaw M)
local notation "TG" => Function.HasTemperateGrowth
local notation "D" => decodeEnergy U⁻¹

theorem reference_reverse :
    MeasurePreserving momentumReverse ρ ρ := by
  have g : MeasurePreserving (fun x : ℝ => -x) (gaussianReal 0 1) (gaussianReal 0 1) :=
    ⟨measurable_neg,by simpa only [neg_zero] using (gaussianReal_map_neg (v:=1) (μ := 0))⟩
  letI : IsProbabilityMeasure (slabMomenta n M) := by unfold slabMomenta; infer_instance
  have m : MeasurePreserving (fun x : Field n M => -x) (slabMomenta n M) (slabMomenta n M) :=
    measurePreserving_pi (fun _ : I => gaussianReal 0 1) _ (fun _ => g)
  letI : IsProbabilityMeasure (referencePosition U) := by
    have h := reference_position_map (n:=n) (M:=M) hν oneSpring he hs
    rw [←h.map_eq]
    exact Measure.isProbabilityMeasure_map h.measurable.aemeasurable
  exact (MeasurePreserving.id (referencePosition U)).prod m

theorem record_reverse_pair {t : ℝ} {f g : Ph → ℂ}
    (i : Integrable (fun z : Ω => f (referencePath U z t)*g (momentumReverse z.1)) law) :
    Integrable (fun x => harmonicTransition U t f (momentumReverse x)*g x) ρ ∧
    (∫ x,harmonicTransition U t f (momentumReverse x)*g x ∂ρ)=
      ∫ z : Ω,f (referencePath U z t)*g (momentumReverse z.1) ∂law := by
  letI := harmonic_probability (n:=n) (M:=M) hν oneSpring he hs
  have h := reference_reverse (n:=n) (M:=M) hν he hs
  have inv : Function.Involutive (momentumReverse (n:=n) (M:=M)) :=
    fun x => by simp [momentumReverse]
  let e : Ph ≃ᵐ Ph :=
    ⟨⟨momentumReverse,momentumReverse,inv,inv⟩,h.measurable,h.measurable⟩
  have m : MeasurableEmbedding (momentumReverse (n:=n) (M:=M)) := e.measurableEmbedding
  let A := fun x => ∫ w,f (referencePath U (x,w) t)*g (momentumReverse x) ∂bathLaw M
  have eq : (fun x => harmonicTransition U t f (momentumReverse x)*g x)=
      fun x => A (momentumReverse x) := by
    funext x
    simp only [A,inv x,integral_mul_const,harmonicTransition]
  rw [eq,integral_prod _ i,h.integral_comp m A]
  exact ⟨h.integrable_comp_of_integrable i.integral_prod_left,rfl⟩

end
end SlabHeat3D
