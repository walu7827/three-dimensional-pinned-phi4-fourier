import SlabHeat3D.TrueForceRays
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal Matrix SchwartzMap
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000

variable {ν ℓ B : ℝ}
local notation "μ" => cellLaw.prod waveLaw
local notation "H" => Lp ℂ 2 (cellLaw.prod waveLaw)
local notation "Fn" => PacketPoint → ℂ

/-- The wave operator acts at fixed X. Integrating its operator inequality
controls differences of the actual joint classes, without a choice of
representatives depending measurably on X. -/
theorem frequency_slice_difference (p : 0<ν) {f g : Fn} (u : MemLp f 2 μ) (v : MemLp g 2 μ)
    {z w : H} (a : BarePositionAction ν p f z) (b : BarePositionAction ν p g w) :
    ‖z-w‖^2≤‖bareCollisionOperator ν p‖^2*(∫ x,‖f x-g x‖^2 ∂μ) := by
  let A := bareCollisionOperator ν p
  have i := (memLp_two_iff_integrable_sq_norm (Lp.memLp (z-w)).aestronglyMeasurable).mp
    (Lp.memLp (z-w))
  have j := (memLp_two_iff_integrable_sq_norm (u.sub v).aestronglyMeasurable).mp (u.sub v)
  have e : ‖z-w‖^2=∫ x,‖(z-w) x‖^2 ∂μ := by
    rw [←real_inner_self_eq_norm_sq,L2.inner_def]
    simp only [real_inner_self_eq_norm_sq]
  rw [e,integral_prod _ i,integral_prod (fun x => ‖f x-g x‖^2) j,←integral_const_mul]
  apply integral_mono_ae i.integral_prod_left (j.integral_prod_left.const_mul _)
  unfold BarePositionAction at a b
  filter_upwards [a,b,Measure.ae_ae_of_ae_prod (Lp.coeFn_sub z w)] with X h k sub
  obtain ⟨r,h⟩ := h
  obtain ⟨s,k⟩ := k
  have q := pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm ((r.sub s).toLp _)) 2
  rw [mul_pow,wave_norm_square,MemLp.toLp_sub r s,map_sub] at q
  refine le_trans (le_of_eq ?_) q
  rw [←real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [sub,h,k,Lp.coeFn_sub (A (r.toLp _)) (A (s.toLp _))] with t d l m n
  rw [real_inner_self_eq_norm_sq,d,Pi.sub_apply,n,Pi.sub_apply]
  exact congrArg (fun v : ℂ => ‖v‖^2) (congrArg₂ (·-·) l m)

end
end SlabHeat3D
