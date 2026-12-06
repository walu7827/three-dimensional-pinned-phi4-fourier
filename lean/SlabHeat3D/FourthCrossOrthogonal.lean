import SlabHeat3D.FourthCrossPair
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
local notation "TG" => Function.HasTemperateGrowth
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4) (hn : 0<n)
local notation "unitSpring" => (zero_le_one : (0:ℝ)≤1)
local notation "W" => hartreeEnergyRoot n M hν unitSpring he hs
local notation "ρ" => referenceGibbs W
open ProbabilityTheory
local notation "e" => (fun a : J => (Pi.single a 1 : J → ℝ))

/-- The two contractions account for the entire quadratic projection.
The cubic product also has other grades, which remain in the residual. -/
theorem fourth_cross_orthogonal (p q r : J → ℝ) (L : ComplexSlots J 2) :
    (fun x => ((fourthCube W r x*fourthTriple W p q x-fourthCross W p q r x:ℝ):ℂ)) ∈
      orthogonalTests ρ (energyAppellTensor W ρ L) := by
  let f := fun x => fourthCube W r x*fourthTriple W p q x
  let g := fourthCross W p q r
  let B := fun (a : Fin 2 → J) x => (f x-g x)*energyAppell W ρ a x
  have hf : TG f := (fourth_cube_growth W r).mul (fourth_triple_step hν he hs p q r).growth
  have hg : TG g := fourth_cross_growth W p q r
  have h (a : Fin 2 → J) : (∫ x,B a x ∂ρ)=0 := by
    have b := fourth_cross_pair hν he hs p q r (e (a 0)) (e (a 1))
    have z : energyAppell W ρ a=fourthPair W (e (a 0)) (e (a 1)) := by
      funext x
      simp only [harmonic_two_chart hν unitSpring he hs,fourthPair,chart_read_value,
        single_dotProduct,one_mul,Pi.single_apply]
    have i : Integrable (fun x => f x*energyAppell W ρ a x) ρ :=
      harmonic_integrable hν unitSpring he hs (hf.mul (energy_appell_growth _ _ _))
    have j : Integrable (fun x => g x*energyAppell W ρ a x) ρ :=
      harmonic_integrable hν unitSpring he hs (hg.mul (energy_appell_growth _ _ _))
    simp only [B,sub_mul]
    rw [integral_sub i j,z]
    exact sub_eq_zero.mpr b
  have i (a) : Integrable (fun x => (B a x:ℂ)*L a) ρ :=
    (harmonic_integrable hν unitSpring he hs
      ((hf.sub hg).mul (energy_appell_growth W ρ a))).ofReal.mul_const _
  have b : (fun x => conj ((f x-g x:ℝ):ℂ)*energyAppellTensor W ρ L x)=
      fun x => ∑ a,(B a x:ℂ)*L a := by
    funext x
    simp only [Complex.conj_ofReal,energyAppellTensor,mul_sum,B,Complex.ofReal_mul,mul_assoc]
  change (fun x => ((f x-g x:ℝ):ℂ)) ∈ orthogonalTests ρ (energyAppellTensor W ρ L)
  constructor
  · rw [b]
    exact integrable_finset_sum _ fun a _ => i a
  · rw [b,integral_finset_sum _ (fun a _ => i a)]
    exact sum_eq_zero fun a _ => by rw [integral_mul_const,integral_complex_ofReal,h,
      Complex.ofReal_zero,zero_mul]

end
end SlabHeat3D
