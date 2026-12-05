import SlabHeat3D.NativeTwoTime
import SlabHeat3D.RecordApproximation
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
open Matrix
open scoped Matrix
variable {ν ℓ : ℝ} (hν : 0<ν) {m : ℕ → ℕ} [∀ n,NeZero (m n)]
    {ε : ℕ → ℝ} (he : ∀ n,0≤ε n) (hs : ∀ n,3*ε n<ν^4)
local notation "oneSpring" => (by norm_num : (0:ℝ)≤1)
local notation "U" => (fun n => hartreeEnergyRoot n (m n) hν oneSpring (he n) (hs n))
local notation "B" => (fun n => bareRoot ν n (m n))
local notation "J" => (fun n => SlabCoord (Site n (m n)))

private theorem pair_from_op {n M : ℕ} [NeZero M]
    (A : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℂ) {G : ℝ}
    (h : ‖energyOp A‖≤G) : PairBound A G :=
  matrix_pair_of_action fun z =>
    (energy_op_action A z).trans (mul_le_mul_of_nonneg_right h (coeff_nonneg _))

/-- R5 (39)–(40) into R6 (52). Use the common covariance bound from
R5 §3. This allows (42) to insert the periodic covariance after the
short-time comparison. Only the two long record legs change here. -/
theorem native_record_limit
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (hm : Tendsto m atTop atTop) (l q : ℝ)
    (C : ∀ n, Matrix (J n) (J n) ℂ) {R : ℝ} (c : ∀ n,PairBound (C n) R) :
    Tendsto (fun j => limsup (fun n =>
      ‖signedContraction (C n) (nativeFace (U n) (l*ε n^2/q))-
        signedContraction (C n)
          (chartProduct (B n) (slabQuantize (faceFejer ν ℓ l q j)))‖) atTop) atTop (𝓝 0) := by
  let D := forwardCost ν 1
  let G := max (max 1 R) (max (D*(1/2)*D) (D*3*D))
  have e (n) := (native_face_identification (n:=n) (M:=m n) hν (he n) (hs n) (l*ε n^2/q)).2
  simp_rw [e]
  obtain ⟨a,b⟩ := physical_product_bounds (ℓ:=ℓ) (m:=m) hν he hs l q
  refine record_approximation (G:=G) _ _ _ ((le_max_left _ _).trans (le_max_left _ _))
    (fun n => matrix_pair_mono (c n)
      ((le_max_right _ _).trans (le_max_left _ _)))
    (fun n => pair_from_op _ ((a n).trans ((le_max_left _ _).trans (le_max_right _ _)))) ?_
    (physical_product_limit hν he hs scale hm l q)
  intro j
  filter_upwards [b j] with n hn
  exact pair_from_op _ (hn.trans ((le_max_right _ _).trans (le_max_right _ _)))

end
end SlabHeat3D
