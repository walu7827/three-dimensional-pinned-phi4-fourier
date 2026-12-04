import SlabHeat3D.FourthHarmonicDissipation
import Mathlib.Analysis.SpecialFunctions.Exponential

namespace SlabHeat3D
open Matrix MeasureTheory
open scoped BigOperators Matrix
noncomputable section
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "T₄" => FourSlots J → ℝ

private def pullSlots (e : FourSlots J ≃ FourSlots J) : (T₄) →ₗ[ℝ] (T₄) where
  toFun F := F ∘ e
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def firstLegLinear (B : Matrix J J ℝ) : (T₄) →ₗ[ℝ] (T₄) where
  toFun := firstCoefficientLeg B
  map_add' F G := by
    funext t; exact congrFun (mulVec_add Bᵀ (fun a => F ((a,t.1.2),t.2)) (fun a => G ((a,t.1.2),t.2))) t.1.1
  map_smul' r F := by
    funext t; exact congrFun (mulVec_smul Bᵀ r (fun a => F ((a,t.1.2),t.2))) t.1.1

def fourthHarmonicOperator (U : Matrix I I ℝ) : (T₄) →L[ℝ] (T₄) :=
  let L := firstLegLinear (energyDriftMatrix U)
  let rot := fun e : FourSlots J ≃ FourSlots J => (pullSlots e).comp (L.comp (pullSlots e.symm))
  (L+rot rotateFour+rot fourRot2+rot fourRot3).toContinuousLinearMap

theorem fourth_harmonic_operator_apply (U : Matrix I I ℝ) (F : T₄) :
    fourthHarmonicOperator U F=fourthHarmonicGenerator U F := rfl

def fourthHarmonicFlow (U : Matrix I I ℝ) (t : ℝ) (F : T₄) : T₄ :=
  NormedSpace.exp (t • fourthHarmonicOperator U) F

theorem fourth_harmonic_flow_zero (U : Matrix I I ℝ) (F : T₄) : fourthHarmonicFlow U 0 F=F := by
  simp [fourthHarmonicFlow]

theorem fourth_harmonic_flow_add (U : Matrix I I ℝ) (s t : ℝ) (F : T₄) :
    fourthHarmonicFlow U (s+t) F=fourthHarmonicFlow U s (fourthHarmonicFlow U t F) := by
  let +nondep : NormedAlgebra ℚ ((T₄) →L[ℝ] (T₄)) := .restrictScalars ℚ ℝ _
  unfold fourthHarmonicFlow
  rw [add_smul,NormedSpace.exp_add_of_commute (((Commute.refl _).smul_left s).smul_right t)]; rfl

theorem fourth_harmonic_flow_derivative (U : Matrix I I ℝ) (F : T₄) (t : ℝ) :
    HasDerivAt (fun s => fourthHarmonicFlow U s F)
      (fourthHarmonicGenerator U (fourthHarmonicFlow U t F)) t := by
  simpa only [map_zero,add_zero,ContinuousLinearMap.mul_apply] using
    (hasDerivAt_exp_smul_const' (fourthHarmonicOperator U) t).clm_apply (hasDerivAt_const t F)

variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg hε hs

theorem physical_fourth_flow_energy (F : T₄) (t : ℝ) :
    HasDerivAt (fun s => quarticCoeffSq (fourthHarmonicFlow U s F))
      (-2*fourthFaceCost (fourthHarmonicFlow U t F)) t := by
  let f := fun s => fourthHarmonicFlow U s F
  let G := fourthHarmonicGenerator U (f t)
  have hd := fourth_harmonic_flow_derivative U F t
  have coord (a : FourSlots J) : HasDerivAt (fun s => f s a) (G a) t :=
    (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : FourSlots J => ℝ) a).hasFDerivAt.comp_hasDerivAt t hd
  have he := HasDerivAt.fun_sum (u:=Finset.univ) (fun a _ => (coord a).pow 2)
  have hl := physical_fourth_harmonic_dissipation hν hg hε hs (f t)
  change (Nat.factorial 4 : ℝ)*(∑ a,f t a*G a)=_ at hl
  norm_num [Nat.factorial] at hl
  convert he using 1
  change -2*fourthFaceCost (f t)=∑ a,((2:ℝ)*(f t a)^1*G a)
  simp only [pow_one,mul_assoc,←Finset.mul_sum]
  linarith only [hl]

theorem physical_fourth_flow_contraction (F : T₄) {s t : ℝ} (hst : s≤t) :
    quarticCoeffSq (fourthHarmonicFlow U t F)≤quarticCoeffSq (fourthHarmonicFlow U s F) := by
  have h := physical_fourth_flow_energy hν hg hε hs F
  exact antitone_of_deriv_nonpos (fun x => (h x).differentiableAt) (fun x => by
    rw [(h x).deriv]; exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (fourth_face_cost_nonneg _)) hst

/-- The finite microscopic return, before Gibbs realization or any kinetic limit. -/
def physicalFourthReturn (C : Matrix J J ℝ) : Matrix J J ℝ :=
  fun a b => ∫ t in (0:ℝ)..(n:ℝ),energyR2Adjoint U⁻¹ (fourthHarmonicFlow U t (energyR2 U⁻¹ C)) a b

theorem physical_fourth_return_symmetric (C : Matrix J J ℝ) (a b : J) :
    physicalFourthReturn hν hg hε hs C a b=physicalFourthReturn hν hg hε hs C b a := by
  unfold physicalFourthReturn
  congr 1; funext t; exact energy_R2_adjoint_symmetric _ _ _ _

end
end SlabHeat3D
