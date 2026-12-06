import SlabHeat3D.Triple213Maps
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
local notation "X" => ComplexSlots J (k+3)
local notation "E" => (I → ComplexSlots J k)
local notation "V" => slabVolume n M
local notation "Z" => gradeMap213 (k:=k+1) (M:=M) p a s
local notation "μ" => volume.restrict (Ioc (0:ℝ) B)
local notation "budget" => (ε*Real.exp (fullGradeExponent ν 1*(((k+5:ℕ):ℝ)+1)^4)≤1/10)
variable {C D : ℝ}
variable {x d : ℝ → (Site n M → ComplexSlots (SlabCoord (Site n M)) k)}

/-- The two integrals use the same base-site square sum. -/
def tails213 (B D : ℝ) (x d : ℝ → E) : Prop :=
  Time213 B x d ∧ (∫ r in (0:ℝ)..B,tailSize213 (x r)^2)≤D ∧
    (∫ r in (0:ℝ)..B,tailSize213 (d r)^2)≤D

theorem tail_integrable213 (h : MemLp x 2 μ) :
    Integrable (fun r => tailSize213 (x r)^2) μ := by
  simp_rw [tail_sq213,cMass]
  apply Integrable.div_const
  apply integrable_finset_sum
  intro i _
  apply integrable_finset_sum
  intro j _
  let f : E →L[ℝ] ComplexSlots J k := ContinuousLinearMap.proj i
  let g : ComplexSlots J k →L[ℝ] ℂ := ContinuousLinearMap.proj j
  have m : MemLp (fun r => x r i j) 2 μ := map_mem213 (g.comp f) h
  exact (memLp_two_iff_integrable_sq_norm m.aestronglyMeasurable).mp m

theorem tail_integral213 (hb : 0≤B) (h : MemLp x 2 μ)
    (v : (∫ r in (0:ℝ)..B,tailSize213 (x r)^2)≤D)
    {f : E → ℝ} (u : ∀ z,0≤f z) (w : ∀ z,f z≤C*tailSize213 z) :
    (∫ r in (0:ℝ)..B,f (x r)^2)≤C^2*D := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left v (sq_nonneg C))
  rw [intervalIntegral.integral_of_le hb,intervalIntegral.integral_of_le hb,←integral_const_mul]
  apply integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
    ((tail_integrable213 h).const_mul _)
  filter_upwards with r
  simpa only [mul_pow] using pow_le_pow_left₀ (u _) (w (x r)) 2

/-- Apply the actual source functional to a time-independent map of
the stacked tails. Linearity will be used for the finite offset expansion. -/
def timeRead213 (hn : 0<n) (hb : 0≤B) (h : Time213 B x d) :
    (E →L[ℝ] X) →ₗ[ℝ] ℂ where
  toFun f := slabRead ν 1 ε B (fun r => Z (f (x r)))
  map_add' f g := by
    simp only [ContinuousLinearMap.add_apply,map_add]
    exact slab_read_add p zero_le_one a hn hb
      (((Z).comp f).continuous.comp_continuousOn h.cont)
      (((Z).comp g).continuous.comp_continuousOn h.cont)
  map_smul' b f := by
    simp only [ContinuousLinearMap.smul_apply,map_smul,RingHom.id_apply]
    exact slab_read_smul p zero_le_one a hn B b (fun r => Z (f (x r)))

def testCost213 (B D : ℝ) (k : ℕ) :=
  √((2+2*B^2)*(2*((k+3).factorial:ℝ))*D)

theorem time_bound213 (hn : 0<n) (hb : 0≤B) (small : budget) (dp : 0≤D)
    (h : tails213 B D x d) (f : E →L[ℝ] X) (cp : 0≤C)
    (v : ∀ z,layerSize (f z)≤C*tailSize213 z) :
    ‖timeRead213 p a s hn hb h.1 f‖≤testCost213 B D k*C := by
  have t := map_time213 ((Z).comp f) h.1
  have e := clock_test_bound p zero_le_one a hn hb t.cont t.vel t.diff
  simp_rw [intervalIntegral.integral_div] at e
  let b := √(2*((k+3).factorial:ℝ))
  have q {u : ℝ → E} (m : MemLp u 2 μ) (w : (∫ r in (0:ℝ)..B,tailSize213 (u r)^2)≤D) :
      timeEnergy n M B (((Z).comp f) ∘ u)≤(b*C)^2*D := by
    have g (z : E) : ‖Z (f z)‖/√V≤b*C*tailSize213 z := by
      rw [mul_assoc]
      exact (grade_size213 p a s (show k+3≤k+5 by omega) small _).trans
        (mul_le_mul_of_nonneg_left (v z) (Real.sqrt_nonneg _))
    have r := tail_integral213 hb m w (fun z => div_nonneg (norm_nonneg (Z (f z)))
      (Real.sqrt_nonneg V)) g
    simp_rw [div_pow,Real.sq_sqrt slab_volume_pos.le,intervalIntegral.integral_div] at r
    exact r
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) cp)).mp
  refine e.trans ((add_le_add
    (mul_le_mul_of_nonneg_left (q (segment_l2 hb h.1.cont) h.2.1) (by norm_num))
    (mul_le_mul_of_nonneg_left (q h.1.vel h.2.2) (by positivity))).trans_eq ?_)
  unfold b
  rw [mul_pow (√_) C,Real.sq_sqrt (by positivity),mul_pow,Real.sq_sqrt (by positivity)]
  ring

end
end SlabHeat3D.EulerSum
