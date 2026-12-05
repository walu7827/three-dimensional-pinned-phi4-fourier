import SlabHeat3D.SlabPolynomial
namespace SlabHeat3D
open Finset MeasureTheory Set Filter Fin.CommRing PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate SchwartzMap
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)

private theorem selected_length (t : SlabMode) (v : J → ℂ) :
    cLength (fun a => if packetMomentum a=t.output then
      v (energyIndex t.input (packetSite a+modeStep t n M)) else 0)≤cLength v := by
  unfold cLength
  apply Real.sqrt_le_sqrt
  have e := Equiv.sum_comp (Equiv.addRight (modeStep t n M))
    (fun x => ‖v (energyIndex t.input x)‖^2)
  change (∑ x,‖v (energyIndex t.input (x+modeStep t n M))‖^2)=_ at e
  apply le_trans (b:=∑ x,‖v (energyIndex t.input x)‖^2)
  · rw [←e]
    cases h : t.output <;> simp [cMass,Fintype.sum_sum_type,packetMomentum,packetSite]
  · rw [cMass,Fintype.sum_sum_type]
    cases h : t.input
    · exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)
    · exact le_add_of_nonneg_left (sum_nonneg fun _ _ => sq_nonneg _)

theorem mode_action_bound (t : SlabMode) {C : ℝ} (cp : 0≤C)
    (hc : ∀ x ∈ Icc (0:ℝ) 1,‖t.coeff x‖≤C) (v : J → ℂ) :
    cLength (fun a => ∑ b,modeMatrix t a b*v b)≤C*cLength v := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (selected_length t v) cp)
  apply packet_diag_bound cp
  intro a
  rw [mode_matrix_action]
  split
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hc _ (row_position_mem _)) (norm_nonneg _)
  · simp

variable {ι : Type*} [Fintype ι]

/-- The fixed-polynomial domination used under the frame integral.
The constant depends on the entire finite family and precedes both sizes. -/
theorem slab_quantize_bound (P : ι → SlabMode) :
    ∃ C : ℝ,0≤C ∧ ∀ n M : ℕ,∀ [NeZero M],∀ v : SlabCoord (Site n M) → ℂ,
      cLength (fun a => ∑ b,slabQuantize P a b*v b)≤C*cLength v := by
  choose c cp hc using fun i => position_coefficient_bound (P i).continuous
  refine ⟨∑ i,c i,sum_nonneg (fun i _ => cp i),?_⟩
  intro n M inst v
  simp_rw [slab_quantize_action]
  rw [sum_mul]
  exact (packet_sum_bound univ (fun i a => ∑ b,modeMatrix (P i) a b*v b)).trans
    (sum_le_sum fun i _ => mode_action_bound _ (cp i) (hc i) v)

end
end SlabHeat3D
