import SlabHeat3D.Same220Lower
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
local notation "Xₙ" => fun n => ComplexSlots (Jₙ n) (k+3)
local notation "Tₙ" => fun n => symmetricTensors (Jₙ n) (k+3)

include ez in
/-- Both gradient cross terms and the sliced multi-point remainder
are small against the entire symmetric output unit ball. -/
theorem weak_same220 (dp : 0≤D) (tp : 0<t) :
    ∀ᶠ n in atTop,∀ s,∀ o E q,DiagonalGradeEstimate (k:=k+2) (W n s) ν 1 (ε n) (radius195 ν 1 k) o E q →
      ∀ x : Tₙ n,separated220 (W n s) D x.val → ∀ y : Tₙ n,
      ‖∑ i,conj (y.val i)*((E (q x)).val-front194 p (a n) s x.val) i‖/slabVolume n (m n)≤
        (ε n^2*t)*layerSize y.val := by
  let C := crossCost194 ν (k+1)
  let A := ((k+3:ℕ):ℝ)^2*driftCost ν 1
  have ap : 0≤A := mul_nonneg (sq_nonneg _) (zero_le_one.trans (drift_cost_one zero_le_one))
  obtain ⟨u,up,pay⟩ := tune220 (2*C+A) tp
  filter_upwards [tiny220 ez (Real.exp (2*gradeExponent ν 1*(((k+3:ℕ):ℝ)+1)^4)),
    projection_same220 (m:=m) p a ez k dp up,slice_projection_same220 (m:=m) p a ez k dp up,
    slices_same220 (m:=m) p a k dp (k+2) true up] with n sm b c d
  intro s o E q diag x hx y
  have h := small_cross194 p (a n) s sm y.property x.property up.le up.le
    (b s x.val hx).1 (c s x.val hx)
  refine (weak194 p (a n) s diag y x).trans (le_trans (add_le_add h
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (d s x.val hx) ap)
      (layer_size_nonneg _))) ?_)
  change ε n^2*(C*(u+u))*layerSize y.val+A*(ε n^2*u)*layerSize y.val≤_
  rw [←add_mul]
  exact mul_le_mul_of_nonneg_right ((le_of_eq (by ring)).trans
    (mul_le_mul_of_nonneg_left pay (sq_nonneg _))) (layer_size_nonneg _)

/-- Inverting the Gram also acts on the first-order selected drift.
Separation pays for this product of first-order terms. -/
theorem product_same220 (dp : 0≤D) (tp : 0<t) :
    ∀ᶠ n in atTop,∀ s,∀ o E q,DiagonalGradeEstimate (k:=k+2) (W n s) ν 1 (ε n) (radius195 ν 1 k) o E q →
      ∀ x : Xₙ n,separated220 (W n s) D x →
      ∀ z : Tₙ n,z.val=selectedDrift (W n s) (W n s)⁻¹ x →
        layerSize ((3*(ε n:ℂ)) • ((E z).val-z.val))≤ε n^2*t := by
  obtain ⟨u,up,pay⟩ := tune220 (3*radius195 ν 1 k) tp
  filter_upwards [selected_small220 (m:=m) p a k dp up] with n h
  intro s o E q diag x hx z hz
  have ep := a n
  have rp : 0≤radius195 ν 1 k := (Real.exp_pos _).le
  have sz : layerSize z.val≤u := by rw [hz]; exact h s x hx
  rw [smul_layer_size,norm_mul,Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ep]
  have w := div_le_div_of_nonneg_right (diag.near z) (Real.sqrt_nonneg (slabVolume n (m n)))
  rw [mul_div_assoc] at w
  refine (mul_le_mul_of_nonneg_left (w.trans (mul_le_mul_of_nonneg_left sz
    (show 0≤ε n*radius195 ν 1 k by positivity))) (show 0≤3*ε n by positivity)).trans ?_
  exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left pay (sq_nonneg _))

end
end SlabHeat3D.EulerSum
