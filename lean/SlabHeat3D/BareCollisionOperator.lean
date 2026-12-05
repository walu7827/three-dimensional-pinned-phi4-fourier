import SlabHeat3D.BareFormMap
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate Matrix
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000

open Fin.CommRing Matrix ProbabilityTheory
variable {n M : ℕ} [NeZero M] {m : ℕ → ℕ} [∀ n,NeZero (m n)]
variable {ν X L : ℝ}
local notation "I" => Site n M
local notation "V" => slabVolume n M
local notation "Fn" => PacketPoint → ℂ
local notation "Side" => PacketPoint → Bool → ℂ

open scoped InnerProductSpace
local notation "H" => Lp ℂ 2 waveLaw

theorem bare_star_norm (y : H) : ‖star y‖=‖y‖ := by
  rw [Lp.norm_def,Lp.norm_def]
  apply congrArg ENNReal.toReal
  apply eLpNorm_congr_norm_ae
  filter_upwards [Lp.coeFn_star y] with k e
  rw [e]
  exact norm_star _

def bareWaveConj : H →L⋆[ℂ] H :=
  let J : H →ₗ⋆[ℂ] H := {
    toFun := star
    map_add' := by
      intro a b
      apply Lp.ext
      filter_upwards [Lp.coeFn_star (a+b),Lp.coeFn_add a b,Lp.coeFn_star a,Lp.coeFn_star b,
        Lp.coeFn_add (star a) (star b)] with k e f g h i
      simp only [e,i,Pi.star_apply,Pi.add_apply,f,g,h,star_add]
    map_smul' := by
      intro c a
      apply Lp.ext
      filter_upwards [Lp.coeFn_star (c • a),Lp.coeFn_smul c a,Lp.coeFn_star a,
        Lp.coeFn_smul (conj c) (star a)] with k e f g h
      simp only [e,h,Pi.star_apply,Pi.smul_apply,f,g,star_smul]
      rfl }
  J.mkContinuous 1 (fun y => by rw [one_mul]; exact (bare_star_norm y).le)

/-- The bounded operator A₃ prescribed by R1. Riesz represents the
bilinear test in its conjugate slot, hence the final conjugation. -/
def bareCollisionOperator (ν : ℝ) (p : 0<ν) : H →L[ℂ] H :=
  let D := InnerProductSpace.toDual ℂ (Lp ℂ 2 waveLaw)
  (bareWaveConj.comp D.symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
    (bareFormMap ν p)

theorem bare_bilinear_test {h : SlabWave → ℂ} (u : MemLp h 2 waveLaw) (y : H) :
    ⟪star y,u.toLp _⟫_ℂ=∫ k,h k*y k ∂waveLaw := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_star y,u.coeFn_toLp] with k a b
  rw [RCLike.inner_apply,a,b]
  simp

theorem bare_operator_inner (p : 0<ν) {h f : SlabWave → ℂ}
    (u : MemLp h 2 waveLaw) (v : MemLp f 2 waveLaw) :
    ⟪star (bareCollisionOperator ν p (v.toLp _)),u.toLp _⟫_ℂ=regularCollisionForm ν p h f := by
  let D := InnerProductSpace.toDual ℂ (Lp ℂ 2 waveLaw)
  change ⟪star (star (D.symm (bareFormMap ν p (v.toLp _)))),u.toLp _⟫_ℂ=_
  rw [star_star,←InnerProductSpace.toDual_apply_apply]
  change D (D.symm _) _=_
  rw [D.apply_symm_apply,bare_form_map p v u]

/-- Identification on every L² test, in the paper's bilinear convention. -/
theorem bare_operator_form (p : 0<ν) {h f : SlabWave → ℂ}
    (u : MemLp h 2 waveLaw) (v : MemLp f 2 waveLaw) :
    (∫ k,h k*(bareCollisionOperator ν p (v.toLp _)) k ∂waveLaw)=regularCollisionForm ν p h f :=
  (bare_bilinear_test u _).symm.trans (bare_operator_inner p u v)

end
end SlabHeat3D
