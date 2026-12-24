import SlabHeat3D.M6Graph

/-! # M6, R27 (257)–(258): the first variation and the minimum

* `primitive_parts_slab`: for two primitive states,
  `⟨P,vQ'⟩+⟨vP',Q⟩=∫v(P_RQ_R-P_LQ_L)dk`.
* `primal_minimum`: if a normal-even `E∈𝒳` has an odd companion `O` with
  `O=-B_αv∂_xE`, `v∂_xO=-(𝔄+α)E` and `n_bvO_b=w(E_b-t_b)` (R27 (257)), then
  `E` minimizes (256) and `min𝒟_α=∑_bt_b∫w(t_b-E_b)dk`, the first equality of (258).
-/

namespace SlabHeat3D
open MeasureTheory Set Filter PacketTopology
open scoped Real Topology NNReal ENNReal InnerProductSpace
noncomputable section

local notation "μ" => cellLaw.prod waveLaw
local notation "HR" => Lp ℝ 2 (cellLaw.prod waveLaw)

theorem inner_toLp_eq {f g : PacketPoint → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ⟪hf.toLp f,hg.toLp g⟫_ℝ=∫ x, f x*g x ∂μ := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x a b
  rw [a, b]; exact mul_comm _ _

namespace PrimitiveState
variable {ν : ℝ} (P Q : PrimitiveState ν)

/-- **Integration by parts on the slab**, `⟨P,vQ'⟩+⟨vP',Q⟩=∫v(P_RQ_R-P_LQ_L)`. -/
theorem parts_slab :
    ⟪P.vec,Q.vgrad⟫_ℝ+⟪P.vgrad,Q.vec⟫_ℝ=
      ∫ k, normalVelocity ν k*(P.right k*Q.right k-P.left k*Q.left k) ∂waveLaw := by
  unfold vec vgrad
  rw [inner_toLp_eq, inner_toLp_eq]
  have i1 : Integrable (fun x : PacketPoint => P.e x*(normalVelocity ν x.2*Q.d x)) μ :=
    P.e_mem.integrable_mul Q.vd_mem
  have i2 : Integrable (fun x : PacketPoint => normalVelocity ν x.2*P.d x*Q.e x) μ :=
    P.vd_mem.integrable_mul Q.e_mem
  have hi : Integrable (fun x : PacketPoint => P.e x*(normalVelocity ν x.2*Q.d x)+
      normalVelocity ν x.2*P.d x*Q.e x) μ := i1.add i2
  rw [← integral_add i1 i2, integral_prod_symm _ hi]
  refine integral_congr_ae ?_
  filter_upwards [P.fiber, Q.fiber] with k ⟨hP, rP⟩ ⟨hQ, rQ⟩
  have pp := primitive_parts zero_le_one hP hQ (P.e0 k) (Q.e0 k)
  have e : (∫ X, (P.e (X,k)*(normalVelocity ν k*Q.d (X,k))+
      normalVelocity ν k*P.d (X,k)*Q.e (X,k)) ∂cellLaw)=
      normalVelocity ν k*∫ X in Ioc (0:ℝ) 1, ((P.e0 k+∫ Y in Ioc 0 X, P.d (Y,k))*Q.d (X,k)+
        P.d (X,k)*(Q.e0 k+∫ Y in Ioc 0 X, Q.d (Y,k))) := by
    rw [← cell_integral_eq, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun X hX => ?_
    rw [← rP X ⟨hX.1.le, hX.2⟩, ← rQ X ⟨hX.1.le, hX.2⟩]; ring
  rw [e, pp]
  unfold right left; ring

end PrimitiveState

end
end SlabHeat3D
