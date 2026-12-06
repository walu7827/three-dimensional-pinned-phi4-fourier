import SlabHeat3D.RaySections
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal Matrix SchwartzMap InnerProductSpace ComplexConjugate Interval ContDiff
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000

variable {ν ℓ B : ℝ}
local notation "H" => Lp ℂ 2 (cellLaw.prod waveLaw)

theorem response_pair_bound (f y : H) : ‖responsePair f y‖≤‖f‖*‖y‖ := by
  have c := integral_mul_norm_le_Lp_mul_Lq (μ:=cellLaw.prod waveLaw) Real.HolderConjugate.two_two
    (f:=⇑f) (g:=⇑y) (by simpa using Lp.memLp f) (by simpa using Lp.memLp y)
  simp only [Real.rpow_two,←Real.sqrt_eq_rpow,←ray_section_square f (Filter.EventuallyEq.refl _ _),
    ←ray_section_square y (Filter.EventuallyEq.refl _ _),Real.sqrt_sq (norm_nonneg _)] at c
  exact (norm_integral_le_integral_norm _).trans (by simpa only [norm_mul] using c)

/-- Outer propagation time a before the change w=ℓa in (116). -/
def packetTimeRead (ℓ B : ℝ) (ψ : ℝ → ℂ) (Y h : ℝ → H) :=
  ∫ a in Ioc 0 B,∫ b in Ioc 0 (ℓ*B),ψ (ℓ*a+b)*responsePair (Y a) (h b)

theorem packet_time_change (hl : 0<ℓ) (hb : 0≤B) (ψ : ℝ → ℂ) (Y h : ℝ → H) :
    (ℓ:ℂ)*packetTimeRead ℓ B ψ Y h=
      ∫ w in Ioc 0 (ℓ*B),∫ b in Ioc 0 (ℓ*B),ψ (w+b)*responsePair (Y (w/ℓ)) (h b) := by
  let F := fun w => ∫ b in Ioc 0 (ℓ*B),ψ (w+b)*responsePair (Y (w/ℓ)) (h b)
  have t := intervalIntegral.integral_comp_mul_left (a:=0) (b:=B) F hl.ne'
  rw [mul_zero,intervalIntegral.integral_of_le hb,
    intervalIntegral.integral_of_le (mul_nonneg hl.le hb)] at t
  have e := congrArg (fun x : ℂ => ℓ • x) t
  dsimp only at e
  rw [smul_smul,mul_inv_cancel₀ hl.ne',one_smul] at e
  simpa only [F,mul_div_cancel_left₀ _ hl.ne',Complex.real_smul,packetTimeRead] using e

/-- The bound used to replace n ε² by ℓ. Only (107) is uniform in n. -/
theorem packet_time_bound (ν : ℝ) (hl : 0<ℓ) {ψ : ℝ → ℂ} (cp : Continuous ψ)
    {Y : ℝ → H} (i : IntegrableOn Y (Ioc 0 B)) :
    ∃ C : ℝ,0<C ∧ ∀ h : ℝ → H,h 0=0 →
      (∀ a b : ℝ,0≤a → 0≤b → ‖h b-h a‖≤responseCost ν ℓ*Real.sqrt |b-a|) →
      ‖packetTimeRead ℓ B ψ Y h‖≤C := by
  obtain ⟨R,t⟩ := (isCompact_Icc (a:=0) (b:=ℓ*B+ℓ*B)).exists_bound_of_continuousOn cp.continuousOn
  let L := responseCost ν ℓ*Real.sqrt (ℓ*B)
  let m := (volume.restrict (Ioc 0 (ℓ*B))).real univ
  let D := fun a => (|R| *(‖Y a‖*L))*m
  let j := ∫ a in Ioc 0 B,D a
  refine ⟨|j|+1,by positivity,fun h h0 gap => ?_⟩
  apply le_trans (b:=j) _ ((le_abs_self j).trans (by linarith))
  have id : IntegrableOn D (Ioc 0 B) := ((i.norm.mul_const L).const_mul |R|).mul_const m
  apply norm_integral_le_of_norm_le id
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with a ha
  apply norm_integral_le_of_norm_le_const
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with b hb
  have v : ‖h b‖≤L := by
    have e := gap 0 b le_rfl hb.1.le
    rw [h0,sub_zero,sub_zero,abs_of_pos hb.1] at e
    exact e.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hb.2) (response_cost_nonneg _ _))
  rw [norm_mul]
  exact mul_le_mul ((t _ ⟨add_nonneg (mul_nonneg hl.le ha.1.le) hb.1.le,
    add_le_add (mul_le_mul_of_nonneg_left ha.2 hl.le) hb.2⟩).trans (le_abs_self R))
    ((response_pair_bound _ _).trans (mul_le_mul_of_nonneg_left v (norm_nonneg _)))
    (norm_nonneg _) (abs_nonneg _)

end
end SlabHeat3D
