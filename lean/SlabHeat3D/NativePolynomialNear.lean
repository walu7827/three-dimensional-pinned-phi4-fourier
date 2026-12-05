import SlabHeat3D.SpatialReplacement
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
open Matrix
open scoped Matrix
variable {ν ℓ : ℝ} (hν : 0<ν) {m : ℕ → ℕ} [∀ n,NeZero (m n)]
    {ε : ℕ → ℝ} (he : ∀ n,0≤ε n)
local notation "oneSpring" => (by norm_num : (0:ℝ)≤1)
local notation "J" => (fun n => SlabCoord (Site n (m n)))
local notation "B" => (fun n => bareRoot ν n (m n))

private theorem full_sequence_near (hs : ∀ n,3*ε n<ν^4)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (hm : Tendsto m atTop atTop) (l q : ℝ) {δ : ℝ} (d : 0<δ) :
    ∀ᶠ j in atTop,∀ᶠ n in atTop,
      hsDistance (nativeFace (hartreeEnergyRoot n (m n) hν oneSpring (he n) (hs n))
        (l*ε n^2/q)) (chartProduct (B n) (slabQuantize (faceFejer ν ℓ l q j)))≤δ := by
  let U := fun n => hartreeEnergyRoot n (m n) hν oneSpring (he n) (hs n)
  let D := forwardCost ν 1
  let G := max (D*(1/2)*D) (D*3*D)
  have dp : 0≤D := zero_le_one.trans (forward_cost_one oneSpring)
  have gp : 0≤G := le_trans (by positivity) (le_max_right _ _)
  have op {n : ℕ} (A : Matrix (J n) (J n) ℂ) (h : ‖energyOp A‖≤G) :
      PairBound A G := matrix_pair_of_action fun v =>
    (energy_op_action A v).trans (mul_le_mul_of_nonneg_right h (coeff_nonneg _))
  obtain ⟨a,b⟩ := physical_product_bounds (ℓ:=ℓ) (m:=m) hν he hs l q
  filter_upwards [(physical_product_limit hν he hs scale hm l q).eventually_lt_const d] with j hj
  have k : ∀ᶠ n in atTop,
      hsDistance (chartProduct (U n) (faceHessian (U n) (l*ε n^2/q)))
        (chartProduct (B n) (slabQuantize (faceFejer ν ℓ l q j)))≤Real.sqrt (2*(G+G)^2) := by
    filter_upwards [b j] with n hn
    exact pair_distance_bound gp _ _ (op _ ((a n).trans (le_max_left _ _)))
      (op _ (hn.trans (le_max_right _ _)))
  filter_upwards [eventually_lt_of_limsup_lt hj (isBoundedUnder_of_eventually_le k)] with n hn
  rw [(native_face_identification hν (he n) (hs n) _).2]
  exact hn.le

/-- The finite prefix need not satisfy the Hartree smallness threshold.
All occurrences of the coupling, including the record frequency, agree
with the given sequence on the eventual set. -/
theorem native_polynomial_near
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (hm : Tendsto m atTop atTop) (l q : ℝ) {δ : ℝ} (d : 0<δ) :
    ∀ᶠ j in atTop,∀ᶠ n in atTop,∃ hs : 3*ε n<ν^4,
      hsDistance (nativeFace (hartreeEnergyRoot n (m n) hν oneSpring (he n) hs)
        (l*ε n^2/q)) (chartProduct (B n) (slabQuantize (faceFejer ν ℓ l q j)))≤δ := by
  have small : ∀ᶠ n in atTop,3*ε n<ν^4 := by
    have t := (flight_coupling_limits he scale).1.const_mul (3:ℝ)
    rw [mul_zero] at t
    exact t.eventually_lt_const (by positivity)
  let e := fun n => if 3*ε n<ν^4 then ε n else 0
  have p (n) : 0≤e n := by unfold e; split; exact he n; exact le_rfl
  have s (n) : 3*e n<ν^4 := by
    unfold e
    split
    · assumption
    · rw [mul_zero]; positivity
  have t : Tendsto (fun n : ℕ => (n:ℝ)*e n^2) atTop (𝓝 ℓ) :=
    scale.congr' (small.mono fun n h => by simp [e,h])
  have eq (n : ℕ) (a b : ℝ) (h : a=b) (pa : 0≤a) (pb : 0≤b)
      (sa : 3*a<ν^4) (sb : 3*b<ν^4) :
      nativeFace (hartreeEnergyRoot n (m n) hν oneSpring pa sa) (l*a^2/q)=
      nativeFace (hartreeEnergyRoot n (m n) hν oneSpring pb sb) (l*b^2/q) := by
    subst b
    rfl
  filter_upwards [full_sequence_near hν p s t hm l q d] with j hj
  filter_upwards [small,hj] with n hn h
  refine ⟨hn,?_⟩
  rw [eq n (ε n) (e n) (by simp [e,hn]) (he n) (p n) hn (s n)]
  exact h

end
end SlabHeat3D
