import SlabHeat3D.Balance224Stage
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

/-- First take the board limit at a fixed positive (220) tolerance,
then remove that tolerance. The loss coefficient b/ℓ tends to one. -/
theorem limit224 {b m v f : ℕ → ℝ} {ℓ B a d c N L R : ℝ}
    (lp : 0<ℓ) (hb : 0<B)
    (scale : Tendsto b atTop (𝓝 ℓ)) (mass : Tendsto m atTop (𝓝 N))
    (loss : Tendsto v atTop (𝓝 L)) (src : Tendsto f atTop (𝓝 R))
    (h : ∀ t : ℝ,0<t → ∀ᶠ n in atTop,
      ((a-b n*d)*m n+b n/ℓ*v n≤f n+2*b n*t*B) ∧ 0≤v n ∧ v n≤c*m n) :
    (a-ℓ*d)*N+L≤R ∧ 0≤L ∧ L≤c*N := by
  refine ⟨?_,ge_of_tendsto loss ((h 1 zero_lt_one).mono fun _ u => u.2.1),
    le_of_tendsto_of_tendsto loss (mass.const_mul c)
      ((h 1 zero_lt_one).mono fun _ u => u.2.2)⟩
  apply le_of_forall_pos_le_add
  intro e ep
  let t := e/(2*ℓ*B)
  have tp : 0<t := by unfold t; positivity
  have q := le_of_tendsto_of_tendsto
    (((tendsto_const_nhds (x:=a) |>.sub (scale.mul_const d)).mul mass).add
      ((scale.div_const ℓ).mul loss))
    (src.add (((scale.const_mul 2).mul_const t).mul_const B))
    ((h t tp).mono fun _ u => u.1)
  rw [div_self lp.ne',one_mul,show 2*ℓ*t*B=e by unfold t; field_simp] at q
  exact q

end
end SlabHeat3D.EulerSum
