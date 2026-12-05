import SlabHeat3D.RayShortMatched
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate Matrix
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

local notation "Field₀" => ℝ → PacketPoint → ℂ
local notation "μ" => cellLaw.prod waveLaw

/-- Bounded convergence after short integration, on the actual joint
position and wave law. The limiting ray can be discontinuous. -/
structure RayEntryLimit (a : ℕ → PacketPoint → ℂ) (f : PacketPoint → ℂ) : Prop where
  cont : ∀ n,Continuous (a n)
  bound : ∃ C : ℝ,0≤C ∧ ∀ n,∀ x : PacketPoint,x.1 ∈ Icc (0:ℝ) 1 → ‖a n x‖≤C
  limit : ∀ᵐ x ∂μ,Tendsto (fun n => a n x) atTop (𝓝 (f x))

theorem ray_short_time {L : ℝ} {a : ℕ → Field₀} {f : Field₀} (h : RayShortLimit L a f) :
    RayEntryLimit (fun n x => ∫ t in Ioc 0 L,a n t x) (fun x => ∫ t in Ioc 0 L,f t x) := by
  obtain ⟨C,p,b⟩ := h.bound
  have bound (n) (x : PacketPoint) (hx : x.1 ∈ Icc (0:ℝ) 1) :
      ∀ᵐ t ∂volume.restrict (Ioc 0 L),‖a n t x‖≤C := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact b n t ⟨ht.1.le,ht.2⟩ x hx
  refine ⟨fun n => bare_time_cont (a:=a n) (h.cont n) L,
    ⟨C*(volume.restrict (Ioc 0 L)).real univ,mul_nonneg p measureReal_nonneg,
      fun n x hx => norm_integral_le_of_norm_le_const (bound n x hx)⟩,?_⟩
  filter_upwards [h.limit,ray_cell_frame] with x hx u
  refine tendsto_integral_of_dominated_convergence (fun _ => C) (fun n =>
    ((h.cont n).comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
    (integrable_const _) (fun n => bound n x u) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact hx t ⟨ht.1.le,ht.2⟩

/-- The same sequence of polynomials used on the original board may
follow the Fejér order to infinity after the size limit. -/
theorem ray_entry_transfer {a b : ℕ → PacketPoint → ℂ} {f : PacketPoint → ℂ}
    (h : RayEntryLimit a f) {j : ℕ → ℕ} (v : Tendsto j atTop atTop)
    (c : ∀ n,Continuous (b n)) {K : ℝ} (p : 0≤K)
    (q : ∀ n,∀ x : PacketPoint,x.1 ∈ Icc (0:ℝ) 1 → ‖a (j n) x-b n x‖≤K*(1/((n:ℝ)+1))) :
    RayEntryLimit b f := by
  obtain ⟨C,s,d⟩ := h.bound
  refine ⟨c,⟨C+K,add_nonneg s p,fun n x hx => ?_⟩,?_⟩
  · have e := norm_sub_le_norm_sub_add_norm_sub (b n x) (a (j n) x) 0
    rw [sub_zero,sub_zero,norm_sub_rev,add_comm] at e
    have u : 1/((n:ℝ)+1)≤1 := (div_le_one (by positivity)).mpr (by simp)
    exact e.trans (add_le_add (d _ x hx) ((q n x hx).trans (mul_le_of_le_one_right p u)))
  · filter_upwards [ray_cell_frame,h.limit] with x hx l
    have t : Tendsto (fun n => a (j n) x-b n x) atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      exact squeeze_zero (fun _ => norm_nonneg _) (fun n => q n x hx)
        (by simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).const_mul K)
    simpa only [Function.comp_apply,sub_sub_cancel,sub_zero] using (l.comp v).sub t

end
end SlabHeat3D
