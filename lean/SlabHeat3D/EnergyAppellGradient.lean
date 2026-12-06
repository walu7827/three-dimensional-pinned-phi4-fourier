import SlabHeat3D.GradeGrowth
import SlabHeat3D.AppellDirection
import SlabHeat3D.PairSlotRemoval
namespace SlabHeat3D
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false

open scoped Matrix ComplexConjugate
variable {n M : ℕ} [NeZero M] {k l L : ℕ}
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Ph" => Phase n M
local notation "T" => DegreeIndex J L
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
    (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg he hs
local notation "γ" => gibbs n M ν g ε
local notation "D" => Real.exp (chartExponent ν g (variationExponent ν g)*((L:ℝ)+1)^2)
local notation "TG" => Function.HasTemperateGrowth

theorem energy_appell_growth (B : Matrix I I ℝ) (m : Measure Ph) (a : Fin k → J) :
    TG (energyAppell B m a) :=
  linear_appell_growth (fun r => energyLeg B (a r)) m univ

theorem energy_tensor_growth (B : Matrix I I ℝ) (m : Measure Ph) (K : (Fin k → J) → ℂ) :
    TG (energyAppellTensor B m K) := by
  apply Function.HasTemperateGrowth.sum
  intro a _
  exact (Complex.ofRealCLM.hasTemperateGrowth.comp
    (energy_appell_growth B m a)).mul (Function.HasTemperateGrowth.const _)

theorem energy_appell_leg (m : Measure Ph) [IsProbabilityMeasure m]
    (a : Fin (k+1) → J) (i : J) (x : Ph) :
    energyPartial U⁻¹ i (energyAppell U m a) x =
      ∑ r,(if a r=i then (1:ℝ) else 0)*energyAppell U m (a ∘ pairedTail r) x := by
  let y := decodeEnergy U⁻¹ (Pi.single i 1)
  refine (linear_appell_direction (fun r => energyLeg U (a r)) m univ x y).trans ?_
  apply sum_congr rfl; intro r _
  have e : energyLeg U (a r) y=(if a r=i then 1 else 0) := by
    change energyChart U y (a r)=_
    rw [show energyChart U y=Pi.single i 1 from
      chart_decode_energy U U⁻¹ (physical_energy_root_inverse hν hg he hs).2.1 _,Pi.single_apply]
  rw [e,←paired_tail_map,appell_map]
  rfl

private theorem complex_tail {X : Type*} [Fintype X] [DecidableEq X]
    (K : (Fin (k+1) → X) → ℂ) (hk : ∀ p t,K (slotPerm p t)=K t)
    (r : Fin (k+1)) (i : X) (w : SlotArray X k) :
    (∑ a,(((if a r=i then (1:ℝ) else 0)*w (a ∘ pairedTail r):ℝ):ℂ)*K a)=
      ∑ t,(w t:ℂ)*K (slotCons i t) := by
  apply Complex.ext
  · simpa [Complex.re_sum] using paired_tail_sum r i (fun a => (K a).re)
      (fun p t => congrArg Complex.re (hk p t)) w
  · simpa [Complex.im_sum] using paired_tail_sum r i (fun a => (K a).im)
      (fun p t => congrArg Complex.im (hk p t)) w

/-- Each labelled occurrence contributes once, including when coordinate
values coincide. Symmetry converts their sum into a single slice. -/
theorem energy_tensor_gradient (m : Measure Ph) [IsProbabilityMeasure m]
    (K : (Fin (k+1) → J) → ℂ) (hk : ∀ p t,K (slotPerm p t)=K t) (i : J) (x : Ph) :
    energyPartial U⁻¹ i (energyAppellTensor U m K) x =
      ((k+1:ℕ):ℂ)*energyAppellTensor U m (fun t => K (slotCons i t)) x := by
  have d (a : Fin (k+1) → J) : HasFDerivAt (fun y => (energyAppell U m a y:ℂ)*K a)
      (K a • Complex.ofRealCLM.comp (fderiv ℝ (energyAppell U m a) x)) x := (Complex.ofRealCLM.hasFDerivAt.comp x
    ((energy_appell_growth U m a).1.differentiable (by simp) x).hasFDerivAt).mul_const (K a)
  have e (a : Fin (k+1) → J) (v : Ph) :
      fderiv ℝ (fun y => (energyAppell U m a y:ℂ)*K a) x v =
        (fderiv ℝ (energyAppell U m a) x v:ℂ)*K a := by
    rw [(d a).fderiv,mul_comm]
    rfl
  unfold energyPartial energyAppellTensor
  rw [fderiv_fun_sum (fun a _ => (d a).differentiableAt),ContinuousLinearMap.sum_apply]
  simp_rw [e]
  change (∑ a,((energyPartial U⁻¹ i (energyAppell U m a) x:ℝ):ℂ)*K a)=_
  simp_rw [energy_appell_leg hν hg he hs,Complex.ofReal_sum,sum_mul]
  rw [sum_comm]
  simp_rw [complex_tail K hk _ i (fun t => energyAppell U m t x)]
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

end
end SlabHeat3D
