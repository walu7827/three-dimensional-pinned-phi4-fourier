import SlabHeat3D.Double148Frame
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Root" => Matrix S S ℝ
local notation "Mat" => Matrix J J ℂ

local notation "Ph" => Phase n M
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "G" => gibbs n M ν 1 ε
local notation "H" => referenceGibbs U

def diff148 (V : Root) (μ ρ : Measure Ph) : Mat := Matrix.of fun b c =>
  ((∫ x,energyChart V x b*energyChart V x c ∂μ)-
    ∫ x,energyChart V x b*energyChart V x c ∂ρ : ℝ)

theorem momentChart148 (V : Root) (μ : Measure Ph)
    (h : ∀ i j,Integrable (fun x => energyLeg (1 : Root) i x*energyLeg 1 j x) μ)
    (b c : J) :
    (∫ x,energyChart V x b*energyChart V x c ∂μ)=
      ∑ i,∑ j,chartEntry V b i*(∫ x,energyLeg (1 : Root) i x*energyLeg 1 j x ∂μ)*chartEntry V c j := by
  have q (i j) := ((h i j).const_mul (chartEntry V b i)).mul_const (chartEntry V c j)
  simp only [←integral_const_mul,←integral_mul_const]
  simp_rw [←integral_finset_sum _ (fun j _ => q _ j)]
  rw [←integral_finset_sum _ (fun i _ => integrable_finset_sum _ fun j _ => q i j)]
  apply integral_congr_ae
  filter_upwards with x
  rw [energy_chart_sum V x b,energy_chart_sum V x c,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  change _=chartEntry V b i*(energyChart (1 : Root) x i*energyChart 1 x j)*chartEntry V c j
  ring

def diffCost148 (ν : ℝ) := forwardCost ν 1*(gapCost44 ν*forwardCost ν 1)

theorem diff148_frame : ReturnFrame (diff148 U G H) (diffCost148 ν*ε^2) := by
  have c : 0≤forwardCost ν 1 := zero_le_one.trans (forward_cost_one zero_le_one)
  have f : ReturnFrame (complexChart U) (forwardCost ν 1) := by
    intro z
    simpa only [Matrix.mulVec,dotProduct,mul_comm (z _)] using hartree_chart_action p a s z
  have g := framePair148 c (mul_nonneg (gap_cost44_nonneg p) (sq_nonneg ε)) f f (delta44_frame p a s)
  have t (i j : J) := (energyLeg (1 : Root) i).hasTemperateGrowth.mul
    (energyLeg (1 : Root) j).hasTemperateGrowth
  have e : (diff148 U G H : J → J → ℂ)=
      fun b c => cPair (delta44 U ν ε) (complexChart U b) (complexChart U c) := by
    funext b d
    rw [diff148,Matrix.of_apply,
      momentChart148 U G (fun i j => (physical_temperate_integrable p zero_le_one a (t i j)).1),
      momentChart148 U H (fun i j => harmonic_integrable p zero_le_one a s (t i j))]
    simp only [cPair,delta44,complexChart,←sum_sub_distrib,Complex.ofReal_sum,
      Complex.ofReal_sub,Complex.ofReal_mul,mul_sub,sub_mul]
  rw [e,diffCost148,show forwardCost ν 1*(gapCost44 ν*forwardCost ν 1)*ε^2=
    forwardCost ν 1*(gapCost44 ν*ε^2*forwardCost ν 1) by ring]
  exact g

end
end SlabHeat3D.EulerSum
