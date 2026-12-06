import SlabHeat3D.Macro190Mix
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192

variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
variable {ν ℓ : ℝ} (p : 0<ν) {ε : ℕ → ℝ} (a : ∀ n,0≤ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
variable {B : ℝ}
variable {D : ℝ} (hd : 0≤D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤D*m n)
variable (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)

variable (hl : 0<ℓ) {α δ : ℝ}

include scale a in
theorem board190_scale :
    ∃ H : ℝ,1≤H ∧ ∀ᶠ n in atTop,ε n*Real.sqrt n≤H := by
  refine ⟨max 1 (Real.sqrt (ℓ+1)),le_max_left _ _,?_⟩
  filter_upwards [scale.eventually_le_const (show ℓ<ℓ+1 by linarith)] with n h
  refine le_trans ?_ (le_max_right _ _)
  simpa only [Real.sqrt_mul (Nat.cast_nonneg n),Real.sqrt_sq (a n),mul_comm]
    using Real.sqrt_le_sqrt h

include scale in
theorem face190_clock (ha : 0<α) (d : 0<δ) (hB : δ≤B) :
    ∃ L : ℝ,0≤L ∧ ∀ n,∃ c : InputClock B L,c.b=faceAngularDensity n (α*ε n^2) δ B := by
  obtain ⟨K,_,h⟩ := face_density_sequence ha d hB ε scale
  let w := fun η : ℝ => K*(1+‖η‖)^(-((3:ℕ):ℝ))
  have i : Integrable w := (integrable_one_add_norm (by norm_num) :
    Integrable (fun η : ℝ => (1+‖η‖)^(-((3:ℕ):ℝ)))).const_mul K
  refine ⟨|∫ η,w η|,abs_nonneg _,fun n => ⟨⟨_,(h n).1,?_,?_⟩,rfl⟩⟩
  · refine (integral_mono (h n).1.norm i ?_).trans (le_abs_self _)
    intro η
    unfold w
    rw [Real.rpow_neg (by positivity),Real.rpow_natCast,Real.norm_eq_abs,←div_eq_mul_inv]
    exact (h n).2.2 η
  intro t ht
  simp_rw [mul_comm (portPhase _ _)]
  exact ((h n).2.1 t (d.le.trans (hB.trans ht))).trans (face_record_clock_stop _ _ hB ht)

include hl in
theorem packet190_clock (hb : 0≤B) (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ))
    (inv : MatchesTime ℓ B β) (u : FixedProduct (ℓ*B)) :
    ∃ L : ℝ,0≤L ∧ ∃ c : InputClock B L,c.b=β u := by
  refine ⟨∫ η,‖β u η‖,integral_nonneg (fun _ => norm_nonneg _),
    ⟨β u,(β u).integrable,le_rfl,?_⟩,rfl⟩
  intro t ht
  simp_rw [mul_comm (portPhase _ _)]
  exact (inv u t (hb.trans ht)).trans (source_time_stop hl u.inside ht)

end
end SlabHeat3D.EulerSum
