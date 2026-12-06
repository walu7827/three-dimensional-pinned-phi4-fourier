import SlabHeat3D.Same220Weak
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology NNReal ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192
open scoped ContDiff
open PacketTopology Fin.CommRing
open scoped Real SchwartzMap FourierTransform ComplexConjugate
variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
variable {ν ℓ : ℝ} (p : 0<ν) {ε : ℕ → ℝ} (a : ∀ n,0≤ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
local notation "W" => fun n (s : 3*ε n<ν^4) => hartreeEnergyRoot n (m n) p zero_le_one (a n) s
variable (ez : Tendsto ε atTop (𝓝 0)) (k : ℕ) {D t : ℝ}
local notation "Iₙ" => fun n => Site n (m n)
local notation "Jₙ" => fun n => SlabCoord (Iₙ n)
local notation "Tₙ" => fun n => symmetricTensors (Jₙ n) (k+3)
local notation "Gₙ" => fun n => gibbs n (m n) ν 1 (ε n)

include ez in
/-- Only the same-leg covariance correction survives subtraction
of the full Gram. Keep the product D_* Cᵀ in that order. -/
theorem mass_same220 (dp : 0≤D) (tp : 0<t) :
    ∀ᶠ n in atTop,∀ s,∀ o E q,DiagonalGradeEstimate (k:=k+2) (W n s) ν 1 (ε n) (radius195 ν 1 k) o E q →
      ∀ x : Tₙ n,separated220 (W n s) D x.val →
      ∀ y : Tₙ n,y.val=harmonicAction (W n s) x.val →
      let U := W n s
      layerSize ((∑ h,slicedPair194 U (Gₙ n) h x.val)+((-3:ℂ)*ε n) • allPairs U⁻¹ y.val-
        (E y).val-(ε n:ℂ)^2 • massShift194 (star194 U ν (ε n)) U x.val)≤ε n^2*t := by
  let L := k+3
  let C := (L:ℝ)*3^(k+2)*forceGapCost ν^2*driftCost ν 1
  have fp := zero_le_one.trans (drift_cost_one (ν:=ν) (g:=1) zero_le_one)
  have cp : 0≤C := by unfold C; positivity
  obtain ⟨u,up,pay⟩ := tune220 (2+(L:ℝ)) tp
  have sm : ∀ᶠ n in atTop,forceGapCost ν*ε n^2≤1 := by
    apply ((ez.pow 2).const_mul (forceGapCost ν)).eventually_le_const
    norm_num
  have small : ∀ᶠ n in atTop,ε n^2*(C*D)≤u := by
    apply ((ez.pow 2).mul_const (C*D)).eventually_le_const
    simpa using up
  filter_upwards [sm,small,projection_same220 (m:=m) p a ez k dp up,
    multi_same220 (m:=m) p a k dp L true up] with n h b proj multi
  intro s o E q diag x hx y hy
  dsimp only
  have corr := (proj s x.val hx).2 o E q diag y hy
  rw [hy] at corr ⊢
  refine (return_bound194 p (a n) s x.val x.property (E y).val).trans ?_
  have z := div_le_div_of_nonneg_right (shift_error194 (k:=k+2) p (a n) s h x.property)
    (Real.sqrt_nonneg (slabVolume n (m n)))
  have first := mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx.1 cp) (sq_nonneg _)).trans b)
    (sq_nonneg (ε n))
  refine (add_le_add (add_le_add (z.trans ((le_of_eq ?_).trans first))
    (sum_le_sum (fun i _ => (multi s x.val hx i).2))) corr).trans ?_
  · unfold C L layerSize
    ring
  · simp only [power194,if_true,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact (le_of_eq (by unfold L; ring)).trans (mul_le_mul_of_nonneg_left pay (sq_nonneg _))

end
end SlabHeat3D.EulerSum
