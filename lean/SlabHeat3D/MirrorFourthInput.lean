import SlabHeat3D.PolarInputMirror
import SlabHeat3D.FourthOutput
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
variable {e : ℝ} (p : 0<ν) (he : 0≤e) (s : 3*e<ν^4)
local notation "W" => hartreeEnergyRoot n M p zero_le_one he s
local notation "basis" => (fun a : J => (Pi.single a 1 : J → ℝ))
open Matrix

private theorem row_pair_exchange {u v a b : J → ℝ}
    (h : ∀ j,u (packetMirror j)=a j) (k : ∀ j,v (packetMirror j)=b j) :
    u ⬝ᵥ v=a ⬝ᵥ b := by
  unfold dotProduct
  rw [←packetMirror.sum_comp]
  simp only [h,k]

private theorem row_exchange {u v a b : J → ℝ}
    (h : ∀ j,u (packetMirror j)=a j) (k : ∀ j,v (packetMirror j)=b j) (x : Ph) :
    returnFourth W u v (slabReflection x)=returnFourth W a b x := by
  have z (j) : energyChart W (slabReflection x) (packetMirror j)=energyChart W x j := by
    rw [energy_chart_mirror p zero_le_one he s,Function.comp_apply,packet_mirror_twice]
  simp only [returnFourth,recordWick,chart_read_value,row_pair_exchange h h,
    row_pair_exchange h k,row_pair_exchange h z,row_pair_exchange k z]

/-- In the propagated fourth input the three position rows and the
remaining coordinate all exchange their labels. Only A changes sign. -/
theorem mirror_fourth_input {A : Quad} (odd : ∀ i j,A (packetMirror i) (packetMirror j)= -A i j)
    {t : ℝ} (ht : 0≤t) (x : Ph) :
    harmonicTransition W t (fourthInput W A) (slabReflection x)=
      -harmonicTransition W t (fourthInput W A) x := by
  have a (y : Ph) : ReadsPolys 4 (fun f => harmonicTransition W t f y) := by
    have r : ReadsPolys 4 (fun g : Ph → ℂ => g y) := ⟨fun _ _ => rfl,fun _ _ => rfl⟩
    exact r.harmonic p he s ht
  have b (i j : J) : oneCoefficientFlow W t (basis (packetMirror i)) (packetMirror j)=
      oneCoefficientFlow W t (basis i) j := by
    rw [←coefficient_entry_apply,←coefficient_entry_apply]
    simp [Pi.single_apply,mul_ite,coefficient_mirror p he s]
  rw [fourth_input_read p he s A (a (slabReflection x)),fourth_input_read p he s A (a x)]
  simp only [fourth_transition p he s ht]
  rw [←mirrorSite.sum_comp,←sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [←packetMirror.sum_comp,←sum_neg_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [row_exchange p he s (polar_flow_mirror p he s t i) (b j),
    show A (.inr (mirrorSite i)) (packetMirror j)= -A (.inr i) j from odd (.inr i) j]
  simp

end
end SlabHeat3D
