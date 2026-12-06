import SlabHeat3D.FourthOutput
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
local notation "TG" => Function.HasTemperateGrowth
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4) (hn : 0<n)
local notation "unitSpring" => (zero_le_one : (0:ℝ)≤1)
local notation "W" => hartreeEnergyRoot n M hν unitSpring he hs
local notation "ρ" => referenceGibbs W
local notation "Root" => Matrix I I ℝ
open ProbabilityTheory

def fourthTest (U : Root) (L : ComplexSlots J 2) (f : Ph → ℂ) :=
  ∫ x,conj (energyAppellTensor U (referenceGibbs U) L x)*f x ∂referenceGibbs U

theorem fourth_complex_integrable {u : Ph → ℂ} (h : TG u) : Integrable u ρ := by
  have a := harmonic_integrable hν unitSpring he hs (Complex.reCLM.hasTemperateGrowth.comp h)
  have b := harmonic_integrable hν unitSpring he hs (Complex.imCLM.hasTemperateGrowth.comp h)
  have c : Integrable (fun x => ((u x).re:ℂ)+((u x).im:ℂ)*Complex.I) ρ :=
    a.ofReal.add (b.ofReal.mul_const _)
  simpa only [Complex.re_add_im] using c

theorem fourth_test_integrable {k : ℕ} (L : ComplexSlots J 2) {f : Ph → ℂ}
    (hf : f ∈ phasePolys n M k) :
    Integrable (fun x => conj (energyAppellTensor W ρ L x)*f x) ρ := by
  let u := fun x => conj (energyAppellTensor W ρ L x)*f x
  have h : TG u := (Complex.conjCLE.toContinuousLinearMap.hasTemperateGrowth.comp
    (energy_tensor_growth W ρ L)).mul (phase_polys_growth hf)
  exact fourth_complex_integrable hν he hs h

theorem fourth_test_reads (L : ComplexSlots J 2) : ReadsPolys 6 (fourthTest W L) where
  add := by
    intro f g a b
    simp only [fourthTest,Pi.add_apply,mul_add]
    exact integral_add (fourth_test_integrable hν he hs L a) (fourth_test_integrable hν he hs L b)
  scale := by
    intro f _ z
    simp only [fourthTest,Pi.smul_apply,smul_eq_mul,mul_left_comm _ z,integral_const_mul]

theorem fourth_normal {f : Ph → ℂ} (hf : f ∈ phasePolys n M 6) (A : Quad) :
    IsHarmonicTwo W f (fourthWick W A) ↔
      ∀ L,fourthTest W L f=fourthTest W L (fourthWick W A) := by
  let g := fourthWick W A
  have hg : g ∈ phasePolys n M 6 :=
    phase_polys_mono (show 2≤6 by decide) (wick_tensor_mem _ _ _)
  have m (L : ComplexSlots J 2) : Integrable (fun x => conj ((f-g) x)*energyAppellTensor W ρ L x) ρ := by
    exact fourth_complex_integrable hν he hs
      ((Complex.conjCLE.toContinuousLinearMap.hasTemperateGrowth.comp
        (phase_polys_growth (Submodule.sub_mem _ hf hg))).mul (energy_tensor_growth W ρ L))
  have k (L : ComplexSlots J 2) : conj (∫ x,conj ((f-g) x)*energyAppellTensor W ρ L x ∂ρ)=
      fourthTest W L f-fourthTest W L g := by
    rw [←integral_conj]
    simp only [map_mul,starRingEnd_self_apply,mul_comm _ (conj _),Pi.sub_apply,mul_sub]
    exact integral_sub (fourth_test_integrable hν he hs L hf) (fourth_test_integrable hν he hs L hg)
  constructor
  · intro h L
    apply sub_eq_zero.mp
    exact (k L).symm.trans (by rw [(h.2 L).2,map_zero])
  · intro h
    refine ⟨⟨_,rfl⟩,fun L => ⟨m L,?_⟩⟩
    apply (starRingEnd ℂ).injective
    rw [map_zero]
    exact (k L).trans (sub_eq_zero.mpr (h L))

end
end SlabHeat3D
