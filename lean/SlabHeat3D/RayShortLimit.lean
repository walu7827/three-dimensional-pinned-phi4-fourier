import SlabHeat3D.BareShortReturn
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate Matrix
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

local notation "Field₀" => ℝ → PacketPoint → ℂ
local notation "μ" => cellLaw.prod waveLaw

/-- R9 §§3,5. The null set is independent of short time. Only the
approximants need be continuous, including across grazing directions. -/
structure RayShortLimit (L : ℝ) (a : ℕ → Field₀) (f : Field₀) : Prop where
  cont : ∀ n,Continuous (Function.uncurry (a n))
  bound : ∃ C : ℝ,0≤C ∧ ∀ n t,t ∈ Icc (0:ℝ) L → ∀ x : PacketPoint,
    x.1 ∈ Icc (0:ℝ) 1 → ‖a n t x‖≤C
  limit : ∀ᵐ x ∂μ,∀ t ∈ Icc (0:ℝ) L,Tendsto (fun n => a n t x) atTop (𝓝 (f t x))

variable {L : ℝ} {a b : ℕ → Field₀} {f g : Field₀}

theorem ray_short_fixed (L : ℝ) {f : Field₀} (h : Continuous (Function.uncurry f)) :
    RayShortLimit L (fun _ => f) f := by
  obtain ⟨C,p,u⟩ := bare_field_bound L h
  exact ⟨fun _ => h,⟨C,p,fun _ => u⟩,ae_of_all _ fun _ _ _ => tendsto_const_nhds⟩

theorem ray_short_add (h : RayShortLimit L a f) (k : RayShortLimit L b g) :
    RayShortLimit L (fun n t x => a n t x+b n t x) (fun t x => f t x+g t x) := by
  obtain ⟨A,p,u⟩ := h.bound
  obtain ⟨B,q,v⟩ := k.bound
  refine ⟨fun n => (h.cont n).add (k.cont n),⟨A+B,add_nonneg p q,fun n t ht x hx =>
    (norm_add_le _ _).trans (add_le_add (u n t ht x hx) (v n t ht x hx))⟩,?_⟩
  filter_upwards [h.limit,k.limit] with x s r
  exact fun t ht => (s t ht).add (r t ht)

theorem ray_short_mul (h : RayShortLimit L a f) (k : RayShortLimit L b g) :
    RayShortLimit L (fun n t x => a n t x*b n t x) (fun t x => f t x*g t x) := by
  obtain ⟨A,p,u⟩ := h.bound
  obtain ⟨B,q,v⟩ := k.bound
  refine ⟨fun n => (h.cont n).mul (k.cont n),⟨A*B,mul_nonneg p q,fun n t ht x hx => ?_⟩,?_⟩
  · rw [norm_mul]
    exact mul_le_mul (u n t ht x hx) (v n t ht x hx) (norm_nonneg _) p
  · filter_upwards [h.limit,k.limit] with x s r
    exact fun t ht => (s t ht).mul (r t ht)

theorem ray_short_reverse (h : RayShortLimit L a f) :
    RayShortLimit L (fun n t x => a n t (reverseWave x)) (fun t x => f t (reverseWave x)) := by
  obtain ⟨A,p,u⟩ := h.bound
  have c : Continuous reverseWave := by unfold reverseWave; fun_prop
  have w : MeasurePreserving reverseWave μ μ :=
    (MeasurePreserving.id cellLaw).prod reverse_wave_law
  exact ⟨fun n => (h.cont n).comp (continuous_fst.prodMk (c.comp continuous_snd)),
    ⟨A,p,fun n t ht x hx => u n t ht (reverseWave x) hx⟩,w.quasiMeasurePreserving.ae h.limit⟩

end
end SlabHeat3D
