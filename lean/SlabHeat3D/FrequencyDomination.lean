import SlabHeat3D.TrueForceRays
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal Matrix SchwartzMap
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000

variable {ν ℓ B : ℝ}
/-- Common domination for the two weights of R13. In the face case
the density itself changes with n. -/
def FrequencyWeight (b : ℕ → ℝ → ℂ) : Prop :=
  (∀ n,Integrable (b n)) ∧ ∃ w : ℝ → ℝ,Integrable w ∧ ∀ n η,‖b n η‖≤w η

theorem face_frequency_weight {α δ : ℝ} (ha : 0<α) (hd : 0<δ) (hl : δ≤B)
    {ε : ℕ → ℝ} (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ)) :
    FrequencyWeight (fun n => faceAngularDensity n (α*ε n^2) δ B) := by
  obtain ⟨C,_,b⟩ := face_density_sequence ha hd hl ε scale
  refine ⟨fun n => (b n).1,fun η => C*(1+‖η‖)^(-((3:ℕ):ℝ)),
    (integrable_one_add_norm (by norm_num) :
      Integrable (fun η : ℝ => (1+‖η‖)^(-((3:ℕ):ℝ)))).const_mul C,fun n η => ?_⟩
  refine ((b n).2.2 η).trans_eq ?_
  dsimp only
  rw [Real.rpow_neg (by positivity),Real.rpow_natCast,Real.norm_eq_abs,div_eq_mul_inv]

theorem packet_frequency_weight (β : 𝓢(ℝ,ℂ)) : FrequencyWeight (fun _ => β) :=
  ⟨fun _ => β.integrable,_,β.integrable.norm,fun _ _ => le_rfl⟩

theorem frequency_weighted_mem {b f : ℝ → ℂ} (i : Integrable b) (m : Measurable f)
    {K : ℝ} (h : ∀ η,‖f η‖≤K) : Integrable (fun η => b η*f η) :=
  (i.norm.mul_const K).mono' (i.aestronglyMeasurable.mul m.aestronglyMeasurable)
    (ae_of_all _ fun η => (norm_mul _ _).trans_le
      (mul_le_mul_of_nonneg_left (h η) (norm_nonneg _)))

/-- Apply dominated convergence to the norm of the weighted difference.
Only eventual boards need the small-coupling condition. -/
theorem frequency_domination {P : ℕ → Prop} {b : ℕ → ℝ → ℂ} (ib : FrequencyWeight b)
    (f : ∀ n,P n → ℝ → ℂ) {K : ℝ}
    (bound : ∀ᶠ n in atTop,∃ s : P n,Measurable (f n s) ∧ ∀ η,‖f n s η‖≤K)
    (lim : ∀ η,∀ r : ℝ,0<r → ∀ᶠ n in atTop,∃ s : P n,‖f n s η‖<r)
    {δ : ℝ} (d : 0<δ) :
    ∀ᶠ n in atTop,∃ s : P n,(∫ η,‖b n η*f n s η‖)<δ := by
  classical
  obtain ⟨i,w,iw,q⟩ := ib
  let g := fun n η => if s : P n then ‖b n η*f n s η‖ else 0
  have a : ∀ᶠ n in atTop,AEStronglyMeasurable (g n) volume ∧
      ∀ᵐ η ∂volume,‖g n η‖≤w η*K := by
    filter_upwards [bound] with n h
    obtain ⟨s,m,t⟩ := h
    simp only [g,dif_pos s]
    refine ⟨(frequency_weighted_mem (i n) m t).norm.aestronglyMeasurable,ae_of_all _ fun η => ?_⟩
    rw [Real.norm_of_nonneg (norm_nonneg _),norm_mul]
    exact mul_le_mul (q n η) (t η) (norm_nonneg _) ((norm_nonneg _).trans (q n η))
  have l (η : ℝ) : Tendsto (fun n => g n η) atTop (𝓝 0) := by
    let t := fun n => if s : P n then ‖f n s η‖ else 0
    have u : Tendsto t atTop (𝓝 0) := by
      apply tendsto_order.2
      constructor
      · intro r hr
        filter_upwards [bound] with n h
        obtain ⟨s,_⟩ := h
        simpa only [t,dif_pos s] using hr.trans_le (norm_nonneg (f n s η))
      · intro r hr
        filter_upwards [lim η r hr] with n h
        obtain ⟨s,h⟩ := h
        simpa only [t,dif_pos s] using h
    have v := u.const_mul (w η)
    rw [mul_zero] at v
    refine squeeze_zero' ?_ ?_ v
    · filter_upwards [bound] with n h
      simp only [g,dif_pos h.choose,norm_nonneg]
    · filter_upwards [bound] with n h
      simp only [g,t,dif_pos h.choose,norm_mul]
      exact mul_le_mul_of_nonneg_right (q n η) (norm_nonneg _)
  have t := tendsto_integral_filter_of_dominated_convergence (fun η => w η*K)
    (a.mono fun _ h => h.1) (a.mono fun _ h => h.2) (iw.mul_const K)
    (f:=fun _ => (0:ℝ)) (ae_of_all _ l)
  rw [integral_zero] at t
  filter_upwards [bound,t.eventually (gt_mem_nhds d)] with n h small
  exact ⟨h.choose,by simpa only [g,dif_pos h.choose] using small⟩

end
end SlabHeat3D
