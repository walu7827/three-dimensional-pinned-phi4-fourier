import SlabHeat3D.PolarInputMirror
import SlabHeat3D.FourthIntegrated
import SlabHeat3D.HarmonicQuadraticInput
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal Matrix
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000

variable {ν : ℝ}
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "Ph" => Phase n M
local notation "Quad" => J → J → ℂ
local notation "I" => Site n M
variable {e : ℝ} (p : 0<ν) (he : 0≤e) (s : 3*e<ν^4)
local notation "W" => hartreeEnergyRoot n M p zero_le_one he s
local notation "basis" => (fun a : J => (Pi.single a 1 : J → ℝ))
open Matrix

private theorem mirror_wick_two {A : Quad}
    (odd : ∀ i j,A (packetMirror i) (packetMirror j)= -A i j) (x : Ph) :
    wickTwo A (energyChart W (slabReflection x))= -wickTwo A (energyChart W x) := by
  unfold wickTwo
  rw [energy_chart_mirror p zero_le_one he s,←mul_neg]
  congr 1
  rw [←packetMirror.sum_comp,←sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [←packetMirror.sum_comp]
  simp only [odd,Function.comp_apply,packet_mirror_twice,packetMirror.injective.eq_iff,
    neg_mul,sum_neg_distrib]

private theorem mirror_force_diagonal {A : Quad} (sym : ∀ i j,A i j=A j i)
    (odd : ∀ i j,A (packetMirror i) (packetMirror j)= -A i j) (i : I) :
    forceDiagonal W (fourthWick W A) (mirrorSite i)= -forceDiagonal W (fourthWick W A) i := by
  have b (j : J) : basis (.inr (mirrorSite i)) (packetMirror j)=basis (.inr i) j := by
    change basis (packetMirror (.inr i)) (packetMirror j)=_
    simp [Pi.single_apply]
  unfold fourthWick
  rw [force_diagonal_read p he s sym,force_diagonal_read p he s sym]
  unfold forcePair cPair
  rw [←packetMirror.sum_comp,←sum_neg_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [←packetMirror.sum_comp]
  simp only [odd,b,polar_site_mirror p he s,mul_neg,neg_mul,sum_neg_distrib]

/-- The lower input produced by the first force retains the mirror
sign, including its internal contraction and its harmonic propagation. -/
theorem mirror_quadratic_input {A : Quad} (sym : ∀ i j,A i j=A j i)
    (odd : ∀ i j,A (packetMirror i) (packetMirror j)= -A i j)
    {t : ℝ} (ht : 0≤t) (x : Ph) :
    let Q := fourthWick W (returnInputMatrix W (forceDiagonal W (fourthWick W A)))
    harmonicTransition W t Q (slabReflection x)= -harmonicTransition W t Q x := by
  let D := returnInputMatrix W (forceDiagonal W (fourthWick W A))
  have d (i j : J) : D (packetMirror i) (packetMirror j)= -D i j := by
    unfold D returnInputMatrix returnSiteMatrix
    rw [←mirrorSite.sum_comp]
    simp only [mirror_force_diagonal p he s sym odd,polar_site_mirror p he s,
      mul_neg,neg_mul,sum_neg_distrib]
  have h (i j : J) : transportedHessian W D t (packetMirror i) (packetMirror j)=
      -transportedHessian W D t i j := by
    unfold transportedHessian cPair
    rw [←packetMirror.sum_comp,←sum_neg_distrib]
    refine sum_congr rfl fun a _ => ?_
    rw [←packetMirror.sum_comp]
    simp only [energyColumn,coefficient_mirror p he s,d,mul_neg,neg_mul,sum_neg_distrib]
  change harmonicTransition W t (fourthWick W D) (slabReflection x)=
    -harmonicTransition W t (fourthWick W D) x
  rw [fourthWick,harmonic_two_tensor p zero_le_one he s,
    harmonic_two_transition p zero_le_one he s ht,harmonic_two_transition p zero_le_one he s ht]
  exact mirror_wick_two p he s h x

end
end SlabHeat3D
