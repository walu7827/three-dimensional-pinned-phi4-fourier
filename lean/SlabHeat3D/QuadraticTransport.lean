import SlabHeat3D.InputPairBound
import SlabHeat3D.FullFaceTrace
namespace SlabHeat3D
open Finset MeasureTheory Set
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Interval Topology NNReal ComplexConjugate
open Filter
open scoped Matrix
variable {n M : ℕ} [NeZero M] {ν g ε : ℝ}
    (hν : 0<ν) (hg : 0≤g) (he : 0≤ε) (hn : 0<n) (hs : 3*ε<ν^4)
local notation "J" => SlabCoord (Site n M)
local notation "U" => hartreeEnergyRoot n M hν hg he hs
local notation "Mat" => Matrix (Site n M) (Site n M) ℝ
local notation "Quad" => J → J → ℂ

/-- A symmetric Hessian H represents (1/2) :zᵀ H z: in energy coordinates. -/
def halfSlots {X : Type*} (H : X → X → ℂ) : ComplexSlots X 2 :=
  fun v => (1/2:ℂ)*H (v 0) (v 1)

def energyColumn (V : Mat) (t : ℝ) (a b : J) := (coefficientEntry V t a b:ℂ)

def transportedHessian (V : Mat) (H : Quad) (t : ℝ) (a b : J) :=
  cPair H (energyColumn V t a) (energyColumn V t b)

theorem transport_half_slots (V : Mat) (H : Quad) (t : ℝ) :
    propagateSlots V t (halfSlots H)=halfSlots (transportedHessian V H t) := by
  funext v
  rw [propagateSlots,←Equiv.sum_comp (finTwoArrowEquiv J).symm,Fintype.sum_prod_type]
  simp only [halfSlots,transportedHessian,cPair,tensorEntry,Fin.prod_univ_two,Complex.ofReal_mul,
    energyColumn,mul_sum]
  apply sum_congr rfl; intro a _
  apply sum_congr rfl; intro b _
  change (coefficientEntry V t (v 0) a:ℂ)*coefficientEntry V t (v 1) b*(1/2*H a b)=_
  ring

theorem transport_cont (V : Mat) (H : Quad) (a b : J) :
    Continuous (fun t => transportedHessian V H t a b) := by
  have h := coefficient_cont V
  unfold transportedHessian cPair energyColumn
  fun_prop

theorem transport_pair_bound {H : Quad} {G : ℝ} (gp : 0≤G) (h : PairBound H G)
    {t : ℝ} (ht : 0≤t) : PairBound (transportedHessian U H t) G := by
  intro x y
  have p (z : J → ℂ) : cLength (fun a => ∑ b,z b*energyColumn U t b a)≤cLength z := by
    simpa only [energyColumn,mul_comm,one_mul,mul_one] using
      transpose_coeff_bound zero_le_one (coefficient_array_contract hν hg he hs ht) z
  have q := pair_expand H x y (energyColumn U t) (energyColumn U t)
  unfold cPair transportedHessian
  rw [←q]
  exact (h _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left (p x) gp)
    (p y) (coeff_nonneg _) (mul_nonneg gp (coeff_nonneg _)))

theorem transport_symmetric {H : Quad} (h : ∀ a b,H a b=H b a) (V : Mat) (t : ℝ) (a b : J) :
    transportedHessian V H t a b=transportedHessian V H t b a := by
  unfold transportedHessian cPair
  rw [sum_comm]
  apply sum_congr rfl; intro i _
  apply sum_congr rfl; intro j _
  rw [h j i]
  ring

end
end SlabHeat3D
