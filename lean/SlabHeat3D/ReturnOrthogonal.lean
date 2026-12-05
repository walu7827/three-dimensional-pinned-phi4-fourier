import SlabHeat3D.ReturnPairTest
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
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4) (hn : 0<n)
local notation "unitSpring" => (zero_le_one : (0:ℝ)≤1)
local notation "W" => hartreeEnergyRoot n M hν unitSpring he hs
local notation "ρ" => referenceGibbs W
local notation "Root" => Matrix I I ℝ
open ProbabilityTheory
local notation "e" => (fun a : J => (Pi.single a 1 : J → ℝ))

theorem return_centered_mean (p q : J → ℝ) :
    Integrable (fun x => chartRead W p x*chartRead W q x-p ⬝ᵥ q) ρ ∧
    (∫ x,chartRead W p x*chartRead W q x-p ⬝ᵥ q ∂ρ)=0 := by
  letI := harmonic_probability (n:=n) (M:=M) hν unitSpring he hs
  have i : Integrable (fun x => chartRead W p x*chartRead W q x) ρ :=
    harmonic_integrable hν unitSpring he hs
      ((chartRead W p).hasTemperateGrowth.mul (chartRead W q).hasTemperateGrowth)
  exact ⟨i.sub (integrable_const _),by rw [integral_sub i (integrable_const _),
    chart_read_pair hν he hs,integral_const,probReal_univ,one_smul,sub_self]⟩

theorem return_fourth_pair (p q v w : J → ℝ) :
    let f := fun x => returnFourth W p q x*(chartRead W v x*chartRead W w x-v ⬝ᵥ w)
    Integrable f ρ ∧ (∫ x,f x ∂ρ)=0 := by
  obtain ⟨g,a,b⟩ := return_fourth_steps hν he hs p q v w
  obtain ⟨i,m⟩ := return_centered_mean hν he hs p q
  obtain ⟨j,k⟩ := return_centered_mean hν he hs p p
  refine ⟨harmonic_integrable hν unitSpring he hs (a.growth.mul
    (((chartRead W v).hasTemperateGrowth.mul (chartRead W w).hasTemperateGrowth).sub
      (Function.HasTemperateGrowth.const _))),?_⟩
  dsimp only
  rw [return_pair_test hν he hs v w a b]
  simp only [pow_two]
  rw [integral_add (i.const_mul _) (j.const_mul _),integral_const_mul,
    integral_const_mul,m,k,mul_zero,mul_zero,add_zero]

theorem return_fourth_orthogonal (p q : J → ℝ) (L : ComplexSlots J 2) :
    (fun x => (returnFourth W p q x:ℂ)) ∈ orthogonalTests ρ (energyAppellTensor W ρ L) := by
  let R := fun a x => returnFourth W p q x*energyAppell W ρ (a : Fin 2 → J) x
  have h (a) : Integrable (R a) ρ ∧ (∫ x,R a x ∂ρ)=0 := by
    have t := return_fourth_pair hν he hs p q (e (a 0)) (e (a 1))
    simpa only [R,harmonic_two_chart hν unitSpring he hs,chart_read_value,single_dotProduct,
      one_mul,Pi.single_apply] using t
  have i (a) : Integrable (fun x => (R a x:ℂ)*L a) ρ := (h a).1.ofReal.mul_const _
  have b : (fun x => conj (returnFourth W p q x:ℂ)*energyAppellTensor W ρ L x)=
      fun x => ∑ a,(R a x:ℂ)*L a := by
    funext x
    simp only [Complex.conj_ofReal,energyAppellTensor,mul_sum,R,Complex.ofReal_mul,mul_assoc]
  constructor
  · rw [b]
    exact integrable_finset_sum _ fun a _ => i a
  · rw [b,integral_finset_sum _ (fun a _ => i a)]
    exact sum_eq_zero fun a _ => by rw [integral_mul_const,integral_complex_ofReal,(h a).2,
      Complex.ofReal_zero,zero_mul]

/-- Membership in the harmonic quadratic space and the normal equations
against every complex Wick tensor, including integrability of the pairing. -/
def IsHarmonicTwo (U : Root) (f g : Ph → ℂ) : Prop :=
  (∃ K : ComplexSlots J 2,g=energyAppellTensor U (referenceGibbs U) K) ∧
    ∀ L : ComplexSlots J 2,f-g ∈ orthogonalTests (referenceGibbs U)
      (energyAppellTensor U (referenceGibbs U) L)

end
end SlabHeat3D
