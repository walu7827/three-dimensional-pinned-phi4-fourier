import SlabHeat3D.Seed217Physical
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology NNReal ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

/-- On the original positive crossing scale, a uniform o(1/√n)
bound pays any prescribed multiple of ε. -/
theorem small_scale218 {ε f : ℕ → ℝ} {ℓ δ : ℝ} (a : ∀ n,0≤ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (lp : 0<ℓ) (zero : Tendsto f atTop (𝓝 0)) (dp : 0<δ) :
    ∀ᶠ n in atTop,f n/Real.sqrt n≤δ*ε n := by
  have p := Real.sqrt_pos.mpr lp
  filter_upwards [eventually_gt_atTop 0,scale.sqrt.eventually
    (lt_mem_nhds (show Real.sqrt ℓ/2<Real.sqrt ℓ by linarith)),
    zero.eventually (gt_mem_nhds (show 0<δ*(Real.sqrt ℓ/2) by positivity))] with n hn h b
  change Real.sqrt ℓ/2<Real.sqrt ((n:ℝ)*ε n^2) at h
  rw [Real.sqrt_mul (Nat.cast_nonneg _),Real.sqrt_sq (a n)] at h
  rw [div_le_iff₀ (by positivity : 0<Real.sqrt n),mul_assoc,mul_comm (ε n)]
  exact le_trans (le_of_lt b) (mul_le_mul_of_nonneg_left h.le dp.le)

end
end SlabHeat3D.EulerSum
