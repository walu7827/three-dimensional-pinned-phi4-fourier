import SlabHeat3D.PacketConcentration
namespace SlabHeat3D
open Finset MeasureTheory Set Filter Fin.CommRing PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate SchwartzMap
variable {n M : ℕ} [NeZero M]

variable (g : 𝓢(ℝ, ℂ)) {b : ∀ n,Fin (n+1)} {X : ℝ}

theorem position_coefficient_bound {a : ℝ → ℂ} (ha : Continuous a) :
    ∃ C : ℝ,0≤C ∧ ∀ x ∈ Icc (0:ℝ) 1,‖a x‖≤C := by
  obtain ⟨C,h⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s:=Icc (0:ℝ) 1) ha.continuousOn
  exact ⟨C,(norm_nonneg _).trans (h 0 (left_mem_Icc.mpr zero_le_one)),h⟩

/-- Freeze the coefficient evaluated at the output row, as in R6 (51). -/
theorem packet_position_limit (hg : (∫ x,‖g x‖^2)=1) (hx : X ∈ Ioo (0:ℝ) 1)
    (hb : Tendsto (fun n : ℕ => ((b n).val:ℝ)/(n:ℝ)) atTop (𝓝 X))
    (k : ℕ → WaveCircle) {a : ℝ → ℂ} (ha : Continuous a) :
    Tendsto (fun n => cLength (fun r : Fin (n+1) => (a (rowPosition r)-a X)*
      normalPacket (wrappedWindow g n) (b n) (k n) r)) atTop (𝓝 0) := by
  obtain ⟨C,cp,h⟩ := position_coefficient_bound ha
  let u := fun n => normalPacket (wrappedWindow g n) (b n) (k n)
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  obtain ⟨δ,d,f⟩ := Metric.continuousAt_iff.mp (ha.continuousAt (x:=X)) (ε/2) (half_pos ep)
  have z := (normal_concentration g hg hx hb k d).const_mul (C+‖a X‖)
  rw [mul_zero] at z
  filter_upwards [wrapped_unit g hg,z.eventually_lt_const (half_pos ep)] with n hu hz
  let v := fun r : Fin (n+1) => (a (rowPosition r)-a X)*u n r
  let w := fun r : Fin (n+1) => if dist (rowPosition r) X<δ then v r else 0
  have near : cLength w≤ε/2*cLength (u n) := by
    apply packet_diag_bound (half_pos ep).le
    intro r
    unfold w
    split
    next e =>
      rw [show v r=_*u n r from rfl,norm_mul]
      exact mul_le_mul_of_nonneg_right (by simpa [dist_eq_norm] using (f e).le) (norm_nonneg _)
    · rw [norm_zero]; positivity
  rw [show cLength (u n)=1 from packet_normal_unit hu _ _,mul_one] at near
  have far : cLength (v-w)<ε/2 := by
    refine lt_of_le_of_lt (packet_diag_bound (add_nonneg cp (norm_nonneg _)) ?_) hz
    intro r
    simp only [Pi.sub_apply,w]
    split
    · simp
    · rw [sub_zero,show v r=_*u n r from rfl,norm_mul]
      exact mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans
        (add_le_add_left (h _ (row_position_mem r)) _)) (norm_nonneg _)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (coeff_nonneg _)]
  have t := coeff_add (v-w) w
  rw [sub_add_cancel] at t
  change cLength v<ε
  linarith

end
end SlabHeat3D
