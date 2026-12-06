import SlabHeat3D.FejerWeight
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

private theorem same_turn {x y : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1)
    (e : unitAngle x=unitAngle y) : x=y := by
  have a : 0<2*π := by positivity
  have h (t : ℝ) (ht : t ∈ Ico (0:ℝ) 1) : 2*π*t ∈ Ico (0:ℝ) (0+2*π) :=
    ⟨mul_nonneg a.le ht.1,by simpa using mul_lt_mul_of_pos_left ht.2 a⟩
  rcases hy.2.eq_or_lt with rfl|lt
  · have z : unitAngle x=unitAngle 0 := by
      rw [e,unitAngle,unitAngle,mul_one,mul_zero,AddCircle.coe_period,AddCircle.coe_zero]
    have u := (AddCircle.coe_eq_coe_iff_of_mem_Ico (h x (Ioo_subset_Ico_self hx))
      (h 0 ⟨le_rfl,zero_lt_one⟩)).mp z
    exact False.elim (hx.1.ne' (mul_left_cancel₀ a.ne' u))
  · exact mul_left_cancel₀ a.ne' ((AddCircle.coe_eq_coe_iff_of_mem_Ico
      (h x (Ioo_subset_Ico_self hx)) (h y ⟨hy.1,lt⟩)).mp e)

theorem packet_chord_nonneg (x y : PacketPoint) : 0≤packetChord x y := by
  unfold packetChord chordSq
  positivity

private theorem packet_chord_eq {x y : PacketPoint} (hx : x.1 ∈ Ioo (0:ℝ) 1)
    (hy : y.1 ∈ Icc (0:ℝ) 1) (h : packetChord x y=0) : x=y := by
  have k (a b : WaveCircle) (u : chordSq a b=0) : a=b := by
    have p : fourier 1 a=fourier 1 b :=
      sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp u))
    rw [fourier_one,fourier_one,Subtype.coe_inj] at p
    exact AddCircle.injective_toCircle (by positivity) p
  have nn (a b : WaveCircle) : 0≤chordSq a b := sq_nonneg _
  unfold packetChord at h
  have a := nn x.2.1 y.2.1
  have b := nn (unitAngle x.1) (unitAngle y.1)
  have c := nn x.2.2.1 y.2.2.1
  have d := nn x.2.2.2 y.2.2.2
  exact Prod.ext (same_turn hx hy (k _ _ (by linarith)))
    (Prod.ext (k _ _ (by linarith)) (Prod.ext (k _ _ (by linarith)) (k _ _ (by linarith))))

/-- Control the error at an interior point even when the periodic
extension has a jump at the walls. No continuity there is needed. -/
theorem interior_chord_bound {f : PacketPoint → ℂ} {C : ℝ} (hc : 0≤C)
    (hf : ∀ y,‖f y‖≤C) {x : PacketPoint} (hx : x.1 ∈ Ioo (0:ℝ) 1)
    (c : ContinuousAt f x) {δ : ℝ} (hd : 0<δ) :
    ∃ L : ℝ,∀ y : PacketPoint,y.1 ∈ Icc (0:ℝ) 1 → ‖f x-f y‖≤δ+L*packetChord x y := by
  have h := c.eventually (Metric.ball_mem_nhds _ hd)
  obtain ⟨U,sub,o,xu⟩ := mem_nhds_iff.mp h
  have near (y : PacketPoint) (hy : y ∈ U) : ‖f x-f y‖≤δ := by
    rw [←dist_eq_norm,dist_comm]
    exact (Metric.mem_ball.mp (sub hy)).le
  let B : Set PacketPoint := (Set.Icc (0:ℝ) 1 ×ˢ Set.univ) ∩ Uᶜ
  have b : IsCompact B := (isCompact_Icc.prod isCompact_univ).inter_right o.isClosed_compl
  rcases B.eq_empty_or_nonempty with e|e
  · refine ⟨0,fun y hy => ?_⟩
    rw [zero_mul,add_zero]
    exact near y (by by_contra a; exact Set.notMem_empty y (e ▸ (show y ∈ B from ⟨⟨hy,trivial⟩,a⟩)))
  have cont : Continuous (packetChord x) := by unfold packetChord; fun_prop
  obtain ⟨z,hz,m⟩ := b.exists_isMinOn e cont.continuousOn
  have p : 0<packetChord x z := (packet_chord_nonneg x z).lt_of_ne (fun a =>
    hz.2 ((packet_chord_eq hx hz.1.1 a.symm) ▸ xu))
  refine ⟨(C+C)/packetChord x z,fun y hy => ?_⟩
  by_cases u : y ∈ U
  · exact (near y u).trans (le_add_of_nonneg_right (mul_nonneg (by positivity) (packet_chord_nonneg _ _)))
  have a := mul_le_mul_of_nonneg_left (m (show y ∈ B from ⟨⟨hy,trivial⟩,u⟩))
    (div_nonneg (add_nonneg hc hc) p.le)
  rw [div_mul_cancel₀ _ p.ne'] at a
  exact (norm_sub_le _ _).trans ((add_le_add (hf x) (hf y)).trans
    (a.trans (le_add_of_nonneg_left hd.le)))

end
end SlabHeat3D
