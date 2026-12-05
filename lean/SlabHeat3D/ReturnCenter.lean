import SlabHeat3D.ReturnSourceConstant
import SlabHeat3D.FourthSource
import SlabHeat3D.GibbsDegreeParity
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open scoped Matrix Interval
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "I" => Site n M
local notation "Root" => Matrix I I ℝ
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "unitSpring" => (zero_le_one : (0:ℝ)≤1)
local notation "W" => hartreeEnergyRoot n M hν unitSpring he hs
local notation "Ph" => Phase n M
local notation "G" => gibbs n M ν 1 ε

theorem return_chart_zero (U : Root) (ν ε : ℝ) (i : J) :
    (∫ x,energyChart U x i ∂gibbs n M ν 1 ε)=0 := by
  have m := physical_gibbs_global_sign (n:=n) (M:=M) ν 1 ε
  have p := energy_chart_linear_poly U i
  have a := m.hasLaw.integral_comp p.temperate.1.continuous.aestronglyMeasurable
  have e : (fun x : Ph => energyChart U (-x) i)=fun x => -energyChart U x i := by
    funext x
    simpa using p.parity x
  change (∫ x,energyChart U (-x) i ∂gibbs n M ν 1 ε)=_ at a
  rw [e,integral_neg] at a
  linarith

/-- For two labels the change of reference law is exactly constant.
The true temperature source kills this constant even for complex tests. -/
theorem return_change_center (hn : 0<n) {T : ℝ} (ht : 0≤T) (ξ : ℝ) (K : ComplexSlots J 2) :
    sourceRead ν 1 ε T ξ (energyAppellTensor W (referenceGibbs W) K)=
      sourceRead ν 1 ε T ξ (energyAppellTensor W G K) := by
  letI := gibbs_probability (n:=n) (M:=M) hν unitSpring he
  let z := ∑ a : Fin 2 → J,
    (((∫ y,energyChart W y (a 0)*energyChart W y (a 1) ∂G) -
      (if a 0=a 1 then 1 else 0):ℝ):ℂ)*K a
  have e : energyAppellTensor W (referenceGibbs W) K-(fun _ => z)=energyAppellTensor W G K := by
    funext x
    rw [Pi.sub_apply,energyAppellTensor,energyAppellTensor]
    unfold z
    rw [←sum_sub_distrib]
    apply sum_congr rfl
    intro a _
    rw [harmonic_two_chart hν unitSpring he hs,energyAppell,
      two_label_centered _ _ (fun j => return_chart_zero W ν ε (a j))]
    simp only [Complex.ofReal_sub]
    ring
  have a := source_read_sub hν unitSpring he hn ξ ht
    (temperate_complex_mem hν unitSpring he (energy_tensor_growth W (referenceGibbs W) K))
    (memLp_const z)
  rw [e,return_source_constant hν he hn ht,sub_zero] at a
  exact a.symm

end
end SlabHeat3D
