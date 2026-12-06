import SlabHeat3D.Balance225Physical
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
variable {B D : ℝ} (hd : 0≤D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤D*m n)

variable {α δ : ℝ}
local notation "X" => fun n l => ComplexSlots (SlabCoord (Site n (m n))) (layerPred l+3)

include scale hd aspect in
/-- Retain eventual boundedness from the finite truncation in (222).
It is needed when recovering convergence from the real-valued limsup. -/
theorem bounded226 (lp : 0<ℓ) (hb : 0<B) (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
    (u : FixedProduct (ℓ*B)) (l : ℕ) (P₀ Q₀ : RealPoly211)
    (w : ℝ → ℂ) (cw : ContDiff ℝ ∞ w) (sw : tsupport w ⊆ Ioo 0 B)
    (y : ∀ n,X n l) (hy : inputs222 p a B g u l P₀ Q₀ y) :
    IsBoundedUnder (· ≤ ·) atTop (target222 p a B l y w) := by
  obtain ⟨P,Q,approx⟩ := periodic_approx211 p zero_lt_one
  obtain ⟨J,h⟩ := (cut222 p a scale hd aspect hb g hg u l P₀ Q₀ P Q w cw sw 0 y hy
    lp (le_refl 0) zero_le_one approx 1 zero_lt_one).exists
  obtain ⟨C,_,b⟩ := bounds222 p a scale hd aspect hb g hg u l P₀ Q₀ P Q w cw sw 0 y hy (le_refl 0)
  refine isBoundedUnder_of_eventually_le (a:=1+gradeCost220 B*Real.exp (0*B)*
    (∑ i ∈ range J,weight222 l 0 ℓ 1 i*(timeFactor218 B (2*(l+i)+4)*size221 l 0 C i))) ?_
  filter_upwards [h,(eventually_all_finset (range J)).mpr (fun i _ => (b i).choose_spec)]
    with n q v
  exact q.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (v i hi).1
      (weight_nonneg222 l 0 lp.le zero_le_one i))
    (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le)))

end
end SlabHeat3D.EulerSum
