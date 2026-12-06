import SlabHeat3D.Same220Mass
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

include ez in
/-- R22 (194) with precisely the uniform size and pair readings
supplied by (215). Substitute the candidate into the actual Gram. -/
theorem diagonal_same220 (dp : 0≤D) (tp : 0<t) :
    ∀ᶠ n in atTop,∀ s,∀ o E q,DiagonalGradeEstimate (k:=k+2) (W n s) ν 1 (ε n) (radius195 ν 1 k) o E q →
      ∀ x : Tₙ n,separated220 (W n s) D x.val →
      let U := W n s
      layerSize ((q x).val-harmonicAction U x.val-
        (3*(ε n:ℂ)) • selectedDrift U U⁻¹ x.val-
        (ε n:ℂ)^2 • massShift194 (star194 U ν (ε n)) U x.val)≤ε n^2*t := by
  let R := radius195 ν 1 k
  let C := ((k+3:ℕ):ℝ)*forceGapCost ν*driftCost ν 1
  have rp : 0≤R := (Real.exp_pos _).le
  have cp : 0≤C := mul_nonneg (mul_nonneg (by positivity) (force_gap_cost_nonneg p))
    (zero_le_one.trans (drift_cost_one zero_le_one))
  obtain ⟨u,up,pay⟩ := tune220 8 tp
  have small : ∀ᶠ n in atTop,ε n*R*(C*D)≤u :=
    ((ez.mul_const R).mul_const (C*D)).eventually_le_const (by simpa using up)
  filter_upwards [small,weak_same220 (m:=m) p a ez k dp up,
    mass_same220 (m:=m) p a ez k dp up,product_same220 (m:=m) p a k dp up]
    with n sm weak mass prod
  intro s o E q diag x hx
  let U := W n s
  let y : Tₙ n := ⟨harmonicAction U x.val,harmonic_action_symmetric U x.property⟩
  let z : Tₙ n := ⟨selectedDrift U U⁻¹ x.val,selected_drift_symmetric U U⁻¹ x.property⟩
  have last := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx.1 cp)
    (mul_nonneg (a n) rp)).trans sm
  refine (close_diagonal194 p (a n) s diag rp x y z rfl rfl
    (mul_nonneg (sq_nonneg _) up.le) (weak s o E q diag x hx)).trans ?_
  refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (add_le_add (add_le_add (mass s o E q diag x hx y rfl) (prod s o E q diag x.val hx z rfl))
      (mul_le_mul_of_nonneg_left last (sq_nonneg _)))) (by norm_num : (0:ℝ)≤2)).trans ?_
  exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left pay (sq_nonneg _))

end
end SlabHeat3D.EulerSum
