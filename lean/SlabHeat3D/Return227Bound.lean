import SlabHeat3D.FourthIntegral
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

/-- Before restoring (111)'s outer density. Uniform in frequency for
the bound, pointwise in frequency for convergence, at a fixed layer. -/
def Small227 (f : ℕ → ℝ → ℂ) : Prop :=
  (∃ K : ℝ,∀ᶠ n in atTop,∀ η,‖f n η‖≤K) ∧
    ∀ η,Tendsto (fun n => f n η) atTop (𝓝 0)

variable {f g : ℕ → ℝ → ℂ}
theorem Small227.add (h : Small227 f) (v : Small227 g) :
    Small227 (fun n η => f n η+g n η) := by
  obtain ⟨K,a⟩ := h.1
  obtain ⟨L,b⟩ := v.1
  refine ⟨⟨K+L,?_⟩,fun η => by simpa using (h.2 η).add (v.2 η)⟩
  filter_upwards [a,b] with n x y η
  exact (norm_add_le ..).trans (add_le_add (x η) (y η))

theorem Small227.scale {w : ℕ → ℝ} {K : ℝ} (h : Small227 f)
    (b : ∀ᶠ n in atTop,|w n|≤K) :
    Small227 (fun n η => (w n:ℂ)*f n η) := by
  obtain ⟨L,u⟩ := h.1
  have t : ∀ᶠ n in atTop,∀ η,‖(w n:ℂ)*f n η‖≤|K| *‖f n η‖ := by
    filter_upwards [b] with n v η
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (v.trans (le_abs_self K)) (norm_nonneg _)
  refine ⟨⟨|K| *L,?_⟩,fun η => ?_⟩
  · filter_upwards [t,u] with n e v η
    exact (e η).trans (mul_le_mul_of_nonneg_left (v η) (abs_nonneg _))
  · apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (t.mono fun _ e => e η) (by simpa using (h.2 η).norm.const_mul |K|)

theorem Small227.sum (f : ℕ → ℕ → ℝ → ℂ) (h : ∀ j,Small227 (f j)) (L : ℕ) :
    Small227 (fun n η => ∑ j ∈ range L,f j n η) := by
  induction L with
  | zero => exact ⟨⟨0,by simp⟩,fun η => by simp⟩
  | succ L ih =>
    simp only [sum_range_succ]
    exact ih.add (h L)

/-- The pointwise limit still precedes frequency integration. The
majorant is integrable once the actual clock weights are restored. -/
def Weighted227 (f : ℕ → ℝ → ℂ) : Prop :=
  (∃ b : ℝ → ℝ,Integrable b ∧ ∀ᶠ n in atTop,∀ η,‖f n η‖≤b η) ∧
    ∀ η,Tendsto (fun n => f n η) atTop (𝓝 0)

theorem Weighted227.add (h : Weighted227 f) (v : Weighted227 g) :
    Weighted227 (fun n η => f n η+g n η) := by
  obtain ⟨b,i,u⟩ := h.1
  obtain ⟨c,j,r⟩ := v.1
  refine ⟨⟨fun η => b η+c η,i.add j,?_⟩,fun η => by simpa using (h.2 η).add (v.2 η)⟩
  filter_upwards [u,r] with n a b η
  exact (norm_add_le ..).trans (add_le_add (a η) (b η))

theorem Weighted227.congr (h : Weighted227 f) (e : ∀ᶠ n in atTop,∀ η,f n η=g n η) :
    Weighted227 g := by
  obtain ⟨b,i,u⟩ := h.1
  refine ⟨⟨b,i,?_⟩,fun η => (h.2 η).congr' (e.mono fun _ w => w η)⟩
  filter_upwards [u,e] with n x y η
  rw [← y η]
  exact x η

theorem Small227.weight (h : Small227 f) {w : ℕ → ℝ → ℂ} {b : ℝ → ℝ}
    (i : Integrable b) (e : ∀ᶠ n in atTop,∀ η,‖w n η‖≤b η) :
    Weighted227 (fun n η => w n η*f n η) := by
  obtain ⟨L,u⟩ := h.1
  have q : ∀ᶠ n in atTop,∀ η,‖w n η*f n η‖≤b η*‖f n η‖ := by
    filter_upwards [e] with n v η
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (v η) (norm_nonneg _)
  refine ⟨⟨fun η => b η*L,i.mul_const L,?_⟩,fun η => ?_⟩
  · filter_upwards [q,u,e] with n v r t η
    exact (v η).trans (mul_le_mul_of_nonneg_left (r η) ((norm_nonneg _).trans (t η)))
  · apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (q.mono fun _ t => t η) (by simpa using (h.2 η).norm.const_mul (b η))

end
end SlabHeat3D.EulerSum
