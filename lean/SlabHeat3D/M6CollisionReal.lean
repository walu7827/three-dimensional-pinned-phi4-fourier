import SlabHeat3D.M6Collision
import SlabHeat3D.AxisCollision

/-! # M6, R27 §4: the collision operator is real and commutes with `ϑ`

The collision form has a real kernel, so `A` commutes with complex conjugation and
maps real functions to real functions: `Re A z=𝔄 Re z`. The pure normal reflection
`ϑ:(X,k)↦(X,ϑk)` commutes with `A`, because `A` acts in every normal cell and commutes
there with the wave reflection (`axis_wave_collision`).
-/

namespace SlabHeat3D
open MeasureTheory Set Filter PacketTopology
open scoped Real Topology NNReal ENNReal InnerProductSpace ComplexConjugate
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

local notation "μ" => cellLaw.prod waveLaw
local notation "H" => Lp ℂ 2 (cellLaw.prod waveLaw)
local notation "HR" => Lp ℝ 2 (cellLaw.prod waveLaw)
local notation "K" => Lp ℂ 2 waveLaw

variable {ν : ℝ} (p : 0<ν)

/-! ### Conjugation -/

theorem collision_difference_conj (a : SlabWave → ℂ) (k : FreeWaves) :
    collisionDifference ν (fun w => conj (a w)) k=conj (collisionDifference ν a k) := by
  simp [collisionDifference, map_sum, Complex.conj_ofReal]

theorem collision_form_conj (a b : SlabWave → ℂ) :
    regularCollisionForm ν p (fun w => conj (a w)) (fun w => conj (b w))=
      conj (regularCollisionForm ν p a b) := by
  unfold regularCollisionForm
  rw [map_mul, ← integral_conj]
  congr 1
  · simp only [map_div₀, map_mul, Complex.conj_ofReal, map_ofNat]
  · congr 1; funext k
    rw [collision_difference_conj, collision_difference_conj, map_div₀, map_mul, map_prod]
    simp [Complex.conj_ofReal]

theorem bare_test_ext {Y Z : K} (h : ∀ g : K, (∫ k, g k*Y k ∂waveLaw)=∫ k, g k*Z k ∂waveLaw) :
    Y=Z := by
  apply star_injective
  apply ext_inner_right ℂ
  intro g
  have a := bare_bilinear_test (Lp.memLp g) Y
  have b := bare_bilinear_test (Lp.memLp g) Z
  rw [Lp.toLp_coeFn] at a b
  rw [a, b, h]

/-- `B(f̄)=\overline{Bf}` for the bare collision operator. -/
theorem bare_collision_conj (f : K) :
    bareCollisionOperator ν p (star f)=star (bareCollisionOperator ν p f) := by
  have v : MemLp (fun k => conj (f k)) 2 waveLaw := (Lp.memLp f).star
  have ev : v.toLp _=star f := Lp.ext (v.coeFn_toLp.trans (Lp.coeFn_star f).symm)
  refine bare_test_ext fun g => ?_
  have u : MemLp (fun k => conj (g k)) 2 waveLaw := (Lp.memLp g).star
  have a := bare_operator_form p (Lp.memLp g) v
  rw [ev] at a
  rw [a]
  have b := bare_operator_form p u (Lp.memLp f)
  rw [Lp.toLp_coeFn] at b
  have c : (∫ k, g k*(star (bareCollisionOperator ν p f)) k ∂waveLaw)=
      conj (∫ k, conj (g k)*bareCollisionOperator ν p f k ∂waveLaw) := by
    rw [← integral_conj]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_star (bareCollisionOperator ν p f)] with k e
    rw [e]; simp
  rw [c, b, ← collision_form_conj]
  simp

/-- `A(z̄)=\overline{Az}`. -/
theorem joint_collision_conj (g : H) :
    jointCollision p (star g)=star (jointCollision p g) := by
  have m : MemLp (fun x => conj (g x)) 2 μ := (Lp.memLp g).star
  have em : m.toLp _=star g := Lp.ext (m.coeFn_toLp.trans (Lp.coeFn_star g).symm)
  have t := joint_collision_iff p m (star (jointCollision p g))
  rw [em] at t
  refine (t.mp ?_).symm
  have d := (joint_collision_iff p (Lp.memLp g) (jointCollision p g)).mpr (by rw [Lp.toLp_coeFn])
  filter_upwards [d, Measure.ae_ae_of_ae_prod (Lp.coeFn_star (jointCollision p g))] with X h s
  obtain ⟨u, h⟩ := h
  have u' : MemLp (fun k => conj (g (X,k))) 2 waveLaw := u.star
  refine ⟨u', ?_⟩
  have eu : u'.toLp _=star (u.toLp _) := by
    apply Lp.ext
    filter_upwards [u'.coeFn_toLp, u.coeFn_toLp, Lp.coeFn_star (u.toLp _)] with k a b c
    rw [a, c, Pi.star_apply, b]; rfl
  rw [eu, bare_collision_conj p]
  filter_upwards [s, h, Lp.coeFn_star (bareCollisionOperator ν p (u.toLp _))] with k a b c
  simp only [Pi.star_apply] at a c ⊢
  rw [a, b, c]

/-! ### Real functions -/

/-- The imaginary part of a complex state. -/
def imagPart : H →L[ℝ] HR := Complex.imCLM.compLpL 2 μ

theorem imag_part_ae (z : H) : (imagPart z : PacketPoint → ℝ) =ᵐ[μ] fun x => (z x).im :=
  ContinuousLinearMap.coeFn_compLpL Complex.imCLM z

theorem real_embed_star (f : HR) : star (realEmbed f)=realEmbed f := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_star (realEmbed f), real_embed_ae f] with x a b
  rw [a, Pi.star_apply, b]; simp

/-- **`A` maps real functions to real functions.** -/
theorem joint_collision_real (f : HR) :
    jointCollision p (realEmbed f)=realEmbed (realCollision p f) := by
  set z := jointCollision p (realEmbed f)
  have hz : star z=z := by rw [← joint_collision_conj, real_embed_star]
  have hzae : ⇑(star z) =ᵐ[μ] ⇑z := by rw [hz]
  apply Lp.ext
  rw [real_collision_apply]
  filter_upwards [real_embed_ae (realPart z), real_part_ae z, Lp.coeFn_star z, hzae] with x a b c d
  rw [a, b]
  have : conj (z x)=z x := c.symm.trans d
  exact (Complex.conj_eq_iff_re.1 this).symm

theorem real_part_embed (f : HR) : realPart (realEmbed f)=f := by
  apply Lp.ext
  filter_upwards [real_part_ae (realEmbed f), real_embed_ae f] with x a b
  rw [a, b, Complex.ofReal_re]

theorem complex_decompose (z : H) : z=realEmbed (realPart z)+(Complex.I:ℂ) • realEmbed (imagPart z) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (realEmbed (realPart z)) ((Complex.I:ℂ) • realEmbed (imagPart z)),
    Lp.coeFn_smul (Complex.I:ℂ) (realEmbed (imagPart z)), real_embed_ae (realPart z),
    real_embed_ae (imagPart z), real_part_ae z, imag_part_ae z] with x a b c d e f
  rw [a, Pi.add_apply, b, Pi.smul_apply, c, d, e, f, smul_eq_mul]
  apply Complex.ext <;> simp

theorem real_part_I_embed (f : HR) : realPart ((Complex.I:ℂ) • realEmbed f)=0 := by
  apply Lp.ext
  filter_upwards [real_part_ae ((Complex.I:ℂ) • realEmbed f),
    Lp.coeFn_smul (Complex.I:ℂ) (realEmbed f), real_embed_ae f, Lp.coeFn_zero ℝ 2 μ] with x a b c d
  rw [a, b, Pi.smul_apply, c, d]; simp

/-- **`Re Az=𝔄 Re z`.** -/
theorem real_part_collision (z : H) :
    realPart (jointCollision p z)=realCollision p (realPart z) := by
  conv_lhs => rw [complex_decompose z]
  rw [map_add, map_smul, joint_collision_real, joint_collision_real, map_add,
    real_part_I_embed, add_zero, real_part_embed]

/-! ### The pure normal reflection -/

theorem normal_point_law :
    MeasurePreserving (fun x : PacketPoint => ((x.1,reflectNormal x.2):PacketPoint)) μ μ :=
  (MeasurePreserving.id cellLaw).prod (axis_wave_law none)

/-- `ϑf(X,k)=f(X,ϑk)` on complex states. -/
def normalPull : H →ₗᵢ[ℂ] H :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun x : PacketPoint => ((x.1,reflectNormal x.2):PacketPoint))
    normal_point_law

/-- `ϑf(X,k)=f(X,ϑk)` on real states. -/
def normalPullR : HR →ₗᵢ[ℝ] HR :=
  Lp.compMeasurePreservingₗᵢ ℝ (fun x : PacketPoint => ((x.1,reflectNormal x.2):PacketPoint))
    normal_point_law

theorem normal_pull_ae (f : H) :
    ⇑(normalPull f) =ᵐ[μ] fun x => f (x.1,reflectNormal x.2) :=
  Lp.coeFn_compMeasurePreserving _ normal_point_law

theorem normal_pullR_ae (f : HR) :
    ⇑(normalPullR f) =ᵐ[μ] fun x => f (x.1,reflectNormal x.2) :=
  Lp.coeFn_compMeasurePreserving _ normal_point_law

/-- **`A` commutes with `ϑ`.** -/
theorem joint_normal_pull (g : H) :
    jointCollision p (normalPull g)=normalPull (jointCollision p g) := by
  have t := joint_collision_iff p (Lp.memLp (normalPull g)) (normalPull (jointCollision p g))
  rw [Lp.toLp_coeFn] at t
  refine (t.mp ?_).symm
  have d := (joint_collision_iff p (Lp.memLp g) (jointCollision p g)).mpr (by rw [Lp.toLp_coeFn])
  have n := (axis_wave_law none).quasiMeasurePreserving
  filter_upwards [d, Measure.ae_ae_of_ae_prod (normal_pull_ae g),
    Measure.ae_ae_of_ae_prod (normal_pull_ae (jointCollision p g))] with X h a b
  obtain ⟨u, h⟩ := h
  let v := u.toLp _
  let w := (Lp.memLp v).comp_measurePreserving (axis_wave_law none)
  have e : (fun k => normalPull g (X,k)) =ᵐ[waveLaw] ⇑v ∘ axisWave none := by
    filter_upwards [a, n.ae u.coeFn_toLp] with k h r
    exact h.trans r.symm
  have l := w.ae_eq e.symm
  refine ⟨l, ?_⟩
  rw [show l.toLp _=w.toLp _ from Lp.ext (l.coeFn_toLp.trans (e.trans w.coeFn_toLp.symm))]
  filter_upwards [b, n.ae h, axis_wave_collision p none v] with k h r q
  exact h.trans (r.trans q.symm)

theorem real_embed_pull (f : HR) : realEmbed (normalPullR f)=normalPull (realEmbed f) := by
  apply Lp.ext
  have n := normal_point_law.quasiMeasurePreserving
  filter_upwards [real_embed_ae (normalPullR f), normal_pullR_ae f, normal_pull_ae (realEmbed f),
    n.ae (real_embed_ae f)] with x a b c d
  rw [a, b, c, d]

theorem real_part_pull (z : H) : realPart (normalPull z)=normalPullR (realPart z) := by
  apply Lp.ext
  have n := normal_point_law.quasiMeasurePreserving
  filter_upwards [real_part_ae (normalPull z), normal_pullR_ae (realPart z), normal_pull_ae z,
    n.ae (real_part_ae z)] with x a b c d
  rw [a, b, c, d]

/-- **`𝔄` commutes with `ϑ`.** -/
theorem real_collision_pull (f : HR) :
    realCollision p (normalPullR f)=normalPullR (realCollision p f) := by
  rw [real_collision_apply, real_collision_apply, real_embed_pull, joint_normal_pull, real_part_pull]

end
end SlabHeat3D
