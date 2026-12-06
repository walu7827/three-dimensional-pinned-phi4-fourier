import SlabHeat3D.FaceProduct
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

/-- The two input matrices to the subsequent contractions have common
operator bounds. The threshold for the periodic one is inside ∀ j. -/
theorem physical_product_bounds (l q : ℝ) :
    let C := forwardCost ν 1
    (∀ n,‖energyOp (chartProduct (U n) (faceHessian (U n) (l*ε n^2/q)))‖≤C*(1/2)*C) ∧
    (∀ j,∀ᶠ n in atTop,
      ‖energyOp (chartProduct (B n) (slabQuantize (faceFejer ν ℓ l q j)))‖≤C*3*C) := by
  have cp : 0≤forwardCost ν 1 := zero_le_one.trans (forward_cost_one oneSpring)
  constructor
  · intro n
    exact energy_op_bound _ (by positivity)
      (chart_product_action _ _ cp (by norm_num) (hartree_chart_action hν (he n) (hs n))
        (packet_action_bound (face_hessian_bound hν oneSpring (he n) (hs n) _)))
  · intro j
    filter_upwards [physical_quantized_eventually hν ℓ l q j m (by norm_num : (2:ℝ)<3)] with n hn
    exact energy_op_bound _ (by positivity)
      (chart_product_action _ _ cp (by norm_num) (bare_chart_action hν) hn)

private theorem bounded_product_limsup {u v : ℕ → ℝ} {b : ℝ} (p : ∀ n,0≤u n)
    (h : ∀ n,u n≤v n) (t : Tendsto v atTop (𝓝 b)) :
    0≤limsup u atTop ∧ limsup u atTop≤b := by
  have a : u ≤ᶠ[atTop] v := Eventually.of_forall h
  have k := isBoundedUnder_of_eventually_le (a.trans (t.eventually_le_const (show b<b+1 by linarith)))
  refine ⟨le_limsup_of_le k ?_,(limsup_le_limsup a
    (isBoundedUnder_of_eventually_ge (Eventually.of_forall p)).isCoboundedUnder_le
    t.isBoundedUnder_le).trans_eq t.limsup_eq⟩
  intro c hc
  obtain ⟨n,hn⟩ := hc.exists
  exact (p n).trans hn

/-- R6 (51) into (52), before momentum readout. Both energy factors
are changed and the middle kernel retains the actual record frequency.
No limit in polynomial degree is taken at fixed slab size. -/
theorem physical_product_limit
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (hm : Tendsto m atTop atTop) (l q : ℝ) :
    Tendsto (fun j => limsup (fun n => hsDistance
      (chartProduct (U n) (faceHessian (U n) (l*ε n^2/q)))
      (chartProduct (B n) (slabQuantize (faceFejer ν ℓ l q j)))) atTop) atTop (𝓝 0) := by
  obtain ⟨g,hg,hg1⟩ := frame_envelope_exists
  let C := forwardCost ν 1
  let E := fun j => matrixSymbolEnergy
    (faceSymbolDifference (faceImpactSymbol ν ℓ l q) (faceFejer ν ℓ l q j))
  let d := fun n => hsDistance (complexChart (U n)) (complexChart (B n))
  let e := fun j n => hsDistance (faceHessian (U n) (l*ε n^2/q))
    (slabQuantize (faceFejer ν ℓ l q j))
  let f := fun j n => hsDistance (chartProduct (U n) (faceHessian (U n) (l*ε n^2/q)))
    (chartProduct (B n) (slabQuantize (faceFejer ν ℓ l q j)))
  have t : Tendsto d atTop (𝓝 0) := physical_chart_limit hν he hs scale m
  have h (j) : 0≤limsup (f j) atTop ∧ limsup (f j) atTop≤C^2*Real.sqrt (E j) := by
    have w : Tendsto (e j) atTop (𝓝 (Real.sqrt (E j))) :=
      (face_polynomial_hs_limit g hg1 hm
        (Eventually.of_forall fun n => face_hessian_bound hν oneSpring (he n) (hs n) _)
        (physical_face_propagation hν he hs scale g hg hg1 l q)
        (faceFejer ν ℓ l q j)).2.sqrt
    have a := (t.const_mul C).add (w.const_mul (C^2))
    rw [mul_zero,zero_add] at a
    exact bounded_product_limsup (fun _ => Real.sqrt_nonneg _)
      (fun n => face_product_distance hν (he n) (hs n) _ _) a
  have a := (face_fejer_energy_limit hν ℓ l q).sqrt.const_mul (C^2)
  rw [Real.sqrt_zero,mul_zero] at a
  exact squeeze_zero (fun j => (h j).1) (fun j => (h j).2) a

end
end SlabHeat3D
