import SlabHeat3D.Transfer223Pair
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

variable {n M k l : ℕ} [NeZero M]
variable {B ν ε ℓ : ℝ}

theorem budget223 {b : ℕ → ℝ} (scale : Tendsto b atTop (𝓝 ℓ)) (lp : 0<ℓ)
    {A : ℝ} (ap : 0≤A) (R : ℝ) {t : ℝ} (tp : 0<t) :
    ∃ d : ℝ,0<d ∧ ∀ᶠ n in atTop,
      b n*(A*d)+b n*d+|b n-ℓ| * R+|ℓ| * d≤t := by
  let D := ℓ*A+ℓ+|ℓ|+1
  have g : 0<D := by unfold D; positivity
  let d := t/D
  have dp : 0<d := div_pos tp g
  refine ⟨d,dp,?_⟩
  have h : ℓ*(A*d)+ℓ*d+|ℓ-ℓ| * R+|ℓ| * d<t := by
    have e : D*d=t := mul_div_cancel₀ t g.ne'
    rw [sub_self,abs_zero]
    unfold D at e
    linarith
  exact (((((scale.mul_const (A*d)).add (scale.mul_const d)).add
    ((scale.sub_const ℓ).abs.mul_const R)).add_const (|ℓ| * d)).eventually (gt_mem_nhds h)).mono
    (fun _ u => le_of_lt u)

end
end SlabHeat3D.EulerSum
