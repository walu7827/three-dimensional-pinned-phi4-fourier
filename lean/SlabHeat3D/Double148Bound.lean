import SlabHeat3D.Double148Glue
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

def doubleCost148 (ν d : ℝ) :=
  ∑ b : Kept148,∑ _ : First148 b,∑ _ : Fin 4,rowCost148 ν d^7*diffCost148 ν^2

/-- R15 (133) applied twice in (130), as required in R17 §3.
Each of the four internal edges of the squared graph contributes
one covariance difference. Its volume factor is paid just once. -/
theorem double148_size {A : Mat} {d L T : ℝ} (k : 0≤d) (h : PairBound A d)
    (l : 0≤L) (u : L≤T) (ξ : ℝ) :
    size44 (doubleMatrix148 U G H (raw148 U A L T ξ))≤doubleCost148 ν d*((T-L)*ε^4) := by
  let D := diff148 U G H
  have step (σ : Equiv.Perm (Fin 6)) :
      size44 (contract148 σ D (raw148 U A L T ξ))≤
        (T-L)*(∑ _ : Fin 4,rowCost148 ν d^7*diffCost148 ν^2*ε^4) := by
    have e : (contract148 σ D (raw148 U A L T ξ) : J → J → ℂ)=
        fun b c => ∫ t in Icc L T,portPhase ξ t*contract148 σ D (labelledSixth U A t) b c :=
      funext fun b => funext fun c => contract148_cut σ D U A L T ξ b c
    rw [e]
    refine sizeIntegral148 u ξ _ (contract148_cont σ D U A) fun t ht => ?_
    rw [contract148_labels]
    exact (sizeSum148 _ _).trans (sum_le_sum fun v _ => closed148_bound p a s σ k h (l.trans ht.1) v)
  rw [double148_exact]
  unfold doubleCost148
  simp only [sum_mul]
  refine (sizeSum148 _ _).trans (sum_le_sum fun b _ =>
    (sizeSum148 _ _).trans (sum_le_sum fun t _ => ?_))
  exact (step (orderLegs148 b t)).trans_eq (by rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring)

theorem layerMatrix148 (X : ComplexSlots J 2) :
    layerSize X=size44 (fun b c => X ![b,c]) := by
  have e : cMass X=cMass (fun x : J × J => X ![x.1,x.2]) := by
    rw [cMass,←Equiv.sum_comp (finTwoArrowEquiv J).symm]
    exact sum_congr rfl fun _ _ => rfl
  rw [layerSize,size44,rowHS,cLength,cLength,e,div_eq_inv_mul]

theorem r17_double148 {A : Mat} {d L T : ℝ} (k : 0≤d) (h : PairBound A d)
    (l : 0≤L) (u : L≤T) (ξ : ℝ) :
    let X := raw148 U A L T ξ
    let C := doubleCost148 ν d*((T-L)*ε^4)
    layerSize (collect148 X (paired148 U G H) 2)≤C ∧
    Real.sqrt (testPower ν 1 ε (piece148 U G X (paired148 U G H)))≤
      Real.sqrt (returnGramCost ν*2)*C := by
  intro X C
  have e : layerSize (collect148 X (paired148 U G H) 2)≤C := by
    rw [layerMatrix148]
    exact double148_size p a s k h l u ξ
  refine ⟨e,(Real.sqrt_le_sqrt (return_quadratic_power p a s _)).trans ?_⟩
  have q : 0≤returnGramCost ν := (Real.exp_pos _).le
  rw [←mul_assoc,Real.sqrt_mul (by positivity : 0≤returnGramCost ν*2),
    Real.sqrt_sq (layer_size_nonneg _)]
  exact mul_le_mul_of_nonneg_left e (Real.sqrt_nonneg _)

end
end SlabHeat3D.EulerSum
