import SlabHeat3D.TrueForceReal
import SlabHeat3D.TrueForceMirror
import SlabHeat3D.EnergyChartMatrix
import SlabHeat3D.ForceSample
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate Matrix
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000

open Fin.CommRing Matrix ProbabilityTheory
variable {n M : ℕ} [NeZero M]
variable {ν : ℝ}
local notation "I" => Site n M

local notation "J" => SlabCoord (Site n M)
local notation "Ph" => Phase n M
variable {e : ℝ} (p : 0<ν) (he : 0≤e) (s : 3*e<ν^4)
local notation "G" => gibbs n M ν 1 e
local notation "W" => hartreeEnergyRoot n M p zero_le_one he s
local notation "cH" => hartreeProfile n M p zero_le_one he s
local notation "A₀" => Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℂ

def trueForceRows (U : Matrix I I ℝ) (A : A₀) (φ : ℂ →ₗ[ℝ] ℝ) (i : I) :=
  chartRead U (fun j => φ (A (.inr i) j))

private theorem chart_axis (U : Matrix I I ℝ) (a b : J) :
    energyChart U (forceAxis a) b=chartEntry U b a := by
  cases a <;> cases b <;> simp [forceAxis,momentumDirection,energyChart,chartEntry,Pi.single_apply,eq_comm]

theorem true_force_row_mass {A : A₀} {K : ℝ} (kp : 0≤K) (h : PairBound A K)
    (φ : ℂ →ₗ[ℝ] ℝ) (hp : ∀ z, |φ z|≤‖z‖) (i : I) :
    (∑ j : J,trueForceRows W A φ i (forceAxis j)^2)≤forwardCost ν 1^2*K^2 := by
  have a : (∑ j,‖A (.inr i) j‖^2)≤K^2 := by
    simpa [cMass,Pi.single_apply,ite_mul,apply_ite norm,ite_pow] using
      input_row_mass kp h (Pi.single (.inr i) 1)
  have b := physical_chart_bound (n:=n) (M:=M) p zero_le_one he s
    (fun j => φ (A (.inr i) j))
  have t (j : J) : trueForceRows W A φ i (forceAxis j)=
      ∑ l,chartEntry W j l*φ (A (.inr i) l) := by
    rw [trueForceRows,chart_read_value,dotProduct]
    apply sum_congr rfl
    intro l _
    rw [chart_axis,physical_chart_symmetric p zero_le_one he s l j,mul_comm]
  simp_rw [t]
  refine b.trans (mul_le_mul_of_nonneg_left ((sum_le_sum ?_).trans a) (sq_nonneg _))
  intro j _
  exact (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) (hp _) 2)

theorem true_force_mirror_zero {A : A₀}
    (odd : ∀ i j,A (packetMirror i) (packetMirror j)= -A i j) (φ : ℂ →ₗ[ℝ] ℝ) :
    (∫ x,trueForceForm cH (trueForceRows W A φ) x ∂G)=0 := by
  let Y := trueForceRows W A φ
  have y (x : Ph) (i : I) : Y (mirrorSite i) (slabReflection x)= -Y i x := by
    simp only [Y,trueForceRows,chart_read_value,dotProduct,energy_chart_mirror p zero_le_one he s,
      Function.comp_apply]
    erw [←packetMirror.sum_comp (fun j : J =>
      φ (A (packetMirror (.inr i)) j)*energyChart W x (packetMirror j)),←sum_neg_distrib]
    simp only [odd,map_neg,neg_mul,packet_mirror_twice]
  have r (x : Ph) : trueForceForm cH Y (slabReflection x)= -trueForceForm cH Y x := by
    unfold trueForceForm
    rw [←mirrorSite.sum_comp (fun i => centeredCubic cH i (slabReflection x)*Y i (slabReflection x)),
      ←sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    rw [y]
    have z : mirrorSite (mirrorSite i)=i := by exact Sum.inr.inj (show Sum.inr (α:=I) (mirrorSite (mirrorSite i))=Sum.inr i from packet_mirror_twice (.inr i))
    simp [centeredCubic,slabReflection,physical_hartree_mirror,z]
  have u := (true_slab_reflection (n:=n) (M:=M) ν e).hasLaw.integral_comp
    (true_force_growth cH Y).1.continuous.aestronglyMeasurable
  change (∫ x,trueForceForm cH Y (slabReflection x) ∂G)=_ at u
  simp_rw [r,integral_neg] at u
  change (∫ x,trueForceForm cH Y x ∂G)=0
  linarith

end
end SlabHeat3D
