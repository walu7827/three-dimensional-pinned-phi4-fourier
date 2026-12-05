import SlabHeat3D.PacketLagPair
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal Matrix SchwartzMap InnerProductSpace ComplexConjugate Interval ContDiff
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000

local notation "H" => Lp ℂ 2 (cellLaw.prod waveLaw)

private theorem response_pair_zero (f : H) : responsePair f 0=0 := by
  apply norm_le_zero_iff.mp
  simpa using response_pair_bound f 0

/-- Return to the total test time t=w+b of (116). The two missing
triangles vanish by h(0)=0 and by the support of ψ respectively. -/
theorem packet_lag_change {T : ℝ} (ht : 0≤T) {ψ : ℝ → ℂ} (cp : Continuous ψ)
    (sp : tsupport ψ ⊆ Ioo 0 T) {Y h : ℝ → H} (i : IntegrableOn Y (Ioc 0 T))
    (ch : ContinuousOn h (Ici 0)) (h0 : h 0=0) :
    let l := fun t => ψ t*(∫ w in Ioc 0 t,responsePair (Y w) (h (t-w)))
    IntegrableOn l (Ioc 0 T) ∧
      (∫ t in Ioc 0 T,l t)=∫ w in Ioc 0 T,∫ b in Ioc 0 T,ψ (w+b)*responsePair (Y w) (h b) := by
  intro l
  let m := volume.restrict (Ioc 0 T)
  let F := fun t w => ψ t*responsePair (Y w) (h (max (t-w) 0))
  have j : Integrable (Function.uncurry F) (m.prod m) := packet_lag_integrable cp i ch
  have a : ∀ᵐ t ∂m,t ∈ Ioc 0 T := ae_restrict_mem measurableSet_Ioc
  have zero (t w : ℝ) (v : t≤w) : F t w=0 := by
    simp [F,max_eq_right (sub_nonpos.mpr v),h0,response_pair_zero]
  have left : (fun t => ∫ w,F t w ∂m) =ᵐ[m] l := by
    filter_upwards [a] with t u
    have e := setIntegral_eq_of_subset_of_forall_diff_eq_zero (μ:=volume)
      (f:=F t) measurableSet_Ioc (Ioc_subset_Ioc (le_refl (0:ℝ)) u.2)
      (fun w v => zero t w (le_of_not_ge fun d => v.2 ⟨v.1.1,d⟩))
    refine e.trans ?_
    unfold l
    rw [←integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with w h
    simp only [F,max_eq_left (sub_nonneg.mpr h.2)]
  refine ⟨j.integral_prod_left.congr left,(integral_congr_ae left).symm.trans
    ((integral_integral_swap (f:=F) j).trans ?_)⟩
  apply integral_congr_ae
  filter_upwards [a] with w u
  have q : T≤w+T := le_add_of_nonneg_left u.1.le
  have d := setIntegral_eq_of_subset_of_forall_diff_eq_zero (μ:=volume)
    (f:=fun t => F t w) measurableSet_Ioc (Ioc_subset_Ioc u.1.le (le_refl T))
    (fun t v => zero t w (le_of_not_gt fun h => v.2 ⟨h,v.1.2⟩))
  have e := setIntegral_eq_of_subset_of_forall_diff_eq_zero (μ:=volume)
    (f:=fun t => F t w) measurableSet_Ioc (Ioc_subset_Ioc (le_refl w) q) (by
      intro t v
      have b : ψ t=0 := by
        by_contra h
        exact v.2 ⟨v.1.1,(sp (subset_tsupport ψ h)).2.le⟩
      simp [F,b])
  refine d.trans (e.symm.trans ?_)
  have t := intervalIntegral.integral_comp_add_left (a:=0) (b:=T) (fun t => F t w) w
  rw [add_zero,intervalIntegral.integral_of_le ht,
    intervalIntegral.integral_of_le (u.2.trans q)] at t
  refine t.symm.trans ?_
  apply integral_congr_ae
  filter_upwards [a] with b v
  simp [F,max_eq_left v.1.le]

end
end SlabHeat3D
