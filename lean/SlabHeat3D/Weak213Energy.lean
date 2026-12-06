import SlabHeat3D.Weak213Static
import SlabHeat3D.Weak213Time
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

open scoped Real NNReal ENNReal ComplexConjugate
variable {ν : ℝ} (p : 0<ν)
variable {n M : ℕ} [NeZero M] {ε B : ℝ} (a : 0≤ε) (s : 3*ε<ν^4)
local notation "I" => Site n M
local notation "J" => SlabCoord I

variable {k : ℕ}
local notation "G" => gibbs n M ν 1 ε
local notation "X" => ComplexSlots J (k+2)
local notation "H" => Lp ℂ 2 G
local notation "V" => slabVolume n M
local notation "L" => equilibriumAction ν 1 ε
local notation "μ" => volume.restrict (Ioc (0:ℝ) B)

theorem energy213 (hb : 0≤B) {x : ℝ → X} (m : MemLp x 2 μ)
    (D : X →L[ℝ] H) {C : ℝ} (h : ∀ y,‖D y‖/√V≤C*layerSize y) :
    timeEnergy n M B (D ∘ x)≤C^2*(∫ r in (0:ℝ)..B,layerSize (x r)^2) := by
  have v : 0<V := slab_volume_pos
  have t : Integrable (fun r => layerSize (x r)^2) μ := by
    simp only [layerSize,div_pow,c_length_sq,cMass]
    apply Integrable.div_const
    apply integrable_finset_sum
    intro i _
    let l : X →L[ℝ] ℂ := ContinuousLinearMap.proj i
    have q : MemLp (fun r => x r i) 2 μ := map_mem213 l m
    exact (memLp_two_iff_integrable_sq_norm q.aestronglyMeasurable).mp q
  have u := map_mem213 D m
  have b := (memLp_two_iff_integrable_sq_norm u.aestronglyMeasurable).mp u
  rw [timeEnergy,intervalIntegral.integral_of_le hb,intervalIntegral.integral_of_le hb,
    ←integral_div,←integral_const_mul]
  apply integral_mono (b.div_const _) (t.const_mul _)
  intro r
  simpa only [Function.comp_apply,div_pow,Real.sq_sqrt v.le,mul_pow] using
    pow_le_pow_left₀ (div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)) (h (x r)) 2

/-- Apply the scalar trace inequality to a norming functional. -/
theorem trace213 (hb : 0<B) {z d : ℝ → H} (h : Time213 B z d) {t : ℝ} (ht : t ∈ Icc 0 B) :
    ‖z t‖^2/V≤(2*timeEnergy n M B z+2*B^2*timeEnergy n M B d)/B := by
  obtain ⟨f,a₀,b⟩ := exists_dual_vector'' ℂ (z t)
  let l := f.restrictScalars ℝ
  have v := map_time213 l h
  have q := time_point_bound hb.le v.cont v.vel v.diff ht
  have m {y : ℝ → H} (u : MemLp y 2 μ) :
      (∫ r in (0:ℝ)..B,‖(l ∘ y) r‖^2)≤∫ r in (0:ℝ)..B,‖y r‖^2 := by
    have w := map_mem213 l u
    simp_rw [intervalIntegral.integral_of_le hb.le]
    apply integral_mono ((memLp_two_iff_integrable_sq_norm w.aestronglyMeasurable).mp w)
      ((memLp_two_iff_integrable_sq_norm u.aestronglyMeasurable).mp u)
    intro r
    exact pow_le_pow_left₀ (norm_nonneg _) ((f.le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) a₀)) 2
  change B*‖f (z t)‖^2≤_ at q
  rw [b,RCLike.norm_ofReal,abs_norm] at q
  have e := q.trans (add_le_add
    (mul_le_mul_of_nonneg_left (m (segment_l2 hb.le h.cont)) (by norm_num))
    (mul_le_mul_of_nonneg_left (m h.vel) (by positivity)))
  apply (le_div_iff₀ hb).mpr
  unfold timeEnergy
  convert div_le_div_of_nonneg_right e (slab_volume_pos (n:=n) (M:=M)).le using 1 <;>
    ring

end
end SlabHeat3D.EulerSum
