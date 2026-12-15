import SlabHeat3D.CollisionPSD
import SlabHeat3D.CompactGap

/-! # M3, Proposition pr:gap: `𝒜` is a positive operator

Paper (Proposition pr:gap): "The form defines a bounded positive
semidefinite operator". The form is Hermitian: exchanging the two tests
conjugates the integrand `D_{\bar g}D_f/∏Ω²`, whose weights are real.
-/

namespace SlabHeat3D
open Finset MeasureTheory Set Filter
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 200000
open scoped Real Topology ComplexConjugate InnerProductSpace
local notation "H" => Lp ℂ 2 waveLaw

variable {ν : ℝ}

theorem bare_inner_form (p : 0<ν) (f g : H) :
    ⟪g,bareCollisionOperator ν p f⟫_ℂ=regularCollisionForm ν p (fun k => conj (g k)) f := by
  have v : MemLp (⇑f) 2 waveLaw := Lp.memLp f
  have u : MemLp (fun k => conj (g k)) 2 waveLaw := (Lp.memLp g).star
  have e := bare_operator_form p u v
  rw [Lp.toLp_coeFn f v] at e
  rw [← e,L2.inner_def]
  apply integral_congr_ae
  filter_upwards with k
  rw [RCLike.inner_apply]; exact mul_comm _ _

/-- **`𝒜` is a positive operator** (symmetric and positive semidefinite). -/
theorem bare_collision_isPositive (p : 0<ν) : (bareCollisionOperator ν p).IsPositive := by
  refine ⟨fun f g => ?_,fun f => ?_⟩
  · change ⟪bareCollisionOperator ν p f,g⟫_ℂ=⟪f,bareCollisionOperator ν p g⟫_ℂ
    rw [← inner_conj_symm,bare_inner_form p,bare_inner_form p]
    unfold regularCollisionForm
    rw [map_mul,← integral_conj]
    congr 1
    · rw [show (9:ℂ)*(π:ℂ)/16=((9*π/16:ℝ):ℂ) by push_cast; ring,Complex.conj_ofReal]
    · refine integral_congr_ae (Eventually.of_forall fun k => ?_)
      simp only [collisionDifference_conj,map_div₀,map_mul,map_prod,map_pow,Complex.conj_conj,
        Complex.conj_ofReal]
      ring
  · change 0 ≤ RCLike.re ⟪bareCollisionOperator ν p f,f⟫_ℂ
    rw [← inner_conj_symm,RCLike.conj_re,(bare_collision_form_nonneg p f).1]
    simpa using (bare_collision_form_nonneg p f).2

end
end SlabHeat3D
