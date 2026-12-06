import SlabHeat3D.Cross148Time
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
local notation "Quad" => J → J → ℂ
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "G" => gibbs n M ν 1 ε
local notation "H" => referenceGibbs U

def crossCost148 (ν C d : ℝ) :=
  ((pairsQuartic148 1).card:ℝ)*(crossPairCost148 ν C d*13)

/-- R17 §2, the il contraction with all choices of the internal pair.
The same bound holds in the true law by the full cumulant Gram estimate. -/
theorem r17_cross148 {A : Mat} {L T C d : ℝ} (k : 0≤d) (h : PairBound A d)
    (l : 0≤L) (c : 0<C)
    (decay : ∀ t ∈ Icc (0:ℝ) T,positionMaximum U U⁻¹ t≤C*(1+t)^(-((7:ℝ)/6)))
    (ξ : ℝ) :
    let X := quarticClass148 (diff148 U G H) (raw148 U A L T ξ) 1
    let b := crossCost148 ν C d*ε^2
    layerSize X≤b ∧ Real.sqrt (testPower ν 1 ε (energyAppellTensor U G X))≤
      Real.sqrt (slotGram148 ν 4*24)*b := by
  intro X b
  have e : layerSize X≤b := by
    unfold X quarticClass148
    refine (sumQuartic148_size _ _ (ε^2*crossPairCost148 ν C d*13) ?_).trans_eq ?_
    · exact fun i hi => crossPair148_cut_size p a s k h l c decay i (mem_filter.mp hi).2 ξ
    · unfold b crossCost148
      ring
  refine ⟨e,(Real.sqrt_le_sqrt (slotPower148 p a s X)).trans ?_⟩
  have j : 0≤slotGram148 ν 4 := (Real.exp_pos _).le
  rw [show ((4:ℕ).factorial:ℝ)=24 by norm_num [Nat.factorial],←mul_assoc,
    Real.sqrt_mul (by positivity : 0≤slotGram148 ν 4*24),Real.sqrt_sq (layer_size_nonneg _)]
  exact mul_le_mul_of_nonneg_left e (Real.sqrt_nonneg _)

theorem crossRead148_bound (hn : 0<n) {B d L C : ℝ} (hb : 0<B) (l : 0≤L) (u : L≤B*n)
    (c : 0<C) (decay : ∀ t ∈ Icc (0:ℝ) (B*n),positionMaximum U U⁻¹ t≤C*(1+t)^(-((7:ℝ)/6)))
    {A : Quad} (k : 0≤d) (h : PairBound A d) (ξ : ℝ) :
    ‖quarticRead148 1 U ν ε L (B*n) ξ A‖≤
      Real.sqrt B*(Real.sqrt (slotGram148 ν 4*24)*(crossCost148 ν C d*ε^2)) := by
  have m := source_read_bound (M:=M) p zero_le_one a hn ξ (l.trans u)
    (temperate_complex_mem p zero_le_one a (energy_tensor_growth U G
      (quarticClass148 (diff148 U G H) (raw148 U (Matrix.of A) L (B*n) ξ) 1)))
  have q : Real.sqrt (B*n/((n:ℝ)+1))≤Real.sqrt B :=
    Real.sqrt_le_sqrt ((div_le_iff₀ (by positivity : 0<(n:ℝ)+1)).mpr (by linarith))
  exact m.trans (mul_le_mul q (r17_cross148 p a s (A:=Matrix.of A) k h l c decay ξ).2
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

end
end SlabHeat3D.EulerSum
