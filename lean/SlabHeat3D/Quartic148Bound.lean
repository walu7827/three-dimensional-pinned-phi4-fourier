import SlabHeat3D.Quartic148Power
import SlabHeat3D.Quartic148Left
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "Mat" => Matrix J J ℂ
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "G" => gibbs n M ν 1 ε
local notation "H" => referenceGibbs U

theorem sumQuartic148_size {I : Type*} (t : Finset I) (F : I → ComplexSlots J 4)
    (d : ℝ) (h : ∀ i ∈ t,layerSize (F i)≤d) :
    layerSize (∑ i ∈ t,F i)≤t.card*d := by
  have v := Real.sqrt_pos.mpr (slab_volume_pos (n:=n) (M:=M))
  rw [layerSize,div_le_iff₀ v,mul_assoc]
  rw [show (∑ i ∈ t,F i)=fun y => ∑ i ∈ t,F i y by funext y; rw [Finset.sum_apply] ]
  exact coeff_sum t F _ (fun i hi => (div_le_iff₀ v).mp (h i hi))

def leftCost148 (ν C d : ℝ) :=
  ((pairsQuartic148 0).card:ℝ)*(4*((1/ν)*diagCost148 ν*(threeCost ν C*(Real.sqrt 2*d))))

/-- R17 §2, the two l legs. Use (131) once before the diagonal
read. Both norms have the same square-root time gain. -/
theorem r17_left148 {A : Mat} {L T C d : ℝ} (k : 0≤d) (h : PairBound A d)
    (l : 0≤L) (ht : 0<T) (c : 0≤C)
    (decay : ∀ t ∈ Icc (0:ℝ) T,positionMaximum U U⁻¹ t≤C*(1+t)^(-((7:ℝ)/6)))
    (ξ : ℝ) :
    let X := quarticClass148 (diff148 U G H) (raw148 U A L T ξ) 0
    let b := leftCost148 ν C d*ε^2*Real.sqrt T
    layerSize X≤b ∧ Real.sqrt (testPower ν 1 ε (energyAppellTensor U G X))≤
      Real.sqrt (slotGram148 ν 4*24)*b := by
  intro X b
  have z := (norm_nonneg _).trans (diagQuartic148_bound (n:=n) (M:=M) p a s 0)
  have q := firstTime148_size p a s k h ht c decay L ξ
  let D := (1/ν)*(diagCost148 ν*ε^2)*(threeCost ν C*Real.sqrt T*(Real.sqrt 2*d))
  have e : layerSize X≤b := by
    unfold X quarticClass148
    refine (sumQuartic148_size _ _ ((Finset.univ : Finset (Fin 4)).card*D) ?_).trans_eq ?_
    · intro i hi
      rw [leftQuartic148_cut _ _ _ l _ _ i (mem_filter.mp hi).2]
      exact sumQuartic148_size _ _ D fun v _ => (replaceQuartic148_size p a s v _).trans
        (mul_le_mul_of_nonneg_left q (mul_nonneg (by positivity) z))
    · simp only [card_univ,Fintype.card_fin,Nat.cast_ofNat,b,leftCost148,D]
      ring
  refine ⟨e,(Real.sqrt_le_sqrt (slotPower148 p a s X)).trans ?_⟩
  have j : 0≤slotGram148 ν 4 := (Real.exp_pos _).le
  rw [show ((4:ℕ).factorial:ℝ)=24 by norm_num [Nat.factorial],←mul_assoc,
    Real.sqrt_mul (by positivity : 0≤slotGram148 ν 4*24),Real.sqrt_sq (layer_size_nonneg _)]
  exact mul_le_mul_of_nonneg_left e (Real.sqrt_nonneg _)

end
end SlabHeat3D.EulerSum
