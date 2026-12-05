import SlabHeat3D.PacketLagChange
import SlabHeat3D.ForwardCollision
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal Matrix SchwartzMap InnerProductSpace ComplexConjugate Interval ContDiff
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000

variable {ν ℓ B : ℝ}
local notation "μ" => cellLaw.prod waveLaw
local notation "H" => Lp ℂ 2 (cellLaw.prod waveLaw)

/-- The propagated packet in kinetic time, evaluated at w/ℓ in
the scaled position variable. -/
theorem kinetic_forward_integrable (p : 0<ν) (hl : 0<ℓ) (hb : 0≤B)
    (f : C(PacketPoint,ℂ)) :
    IntegrableOn (fun w => forwardClass ν f (w/ℓ)) (Ioc 0 (ℓ*B)) := by
  have i := (intervalIntegrable_iff_integrableOn_Ioc_of_le hb).mpr (forward_class_integrable p B f)
  have v := i.comp_mul_left (c:=ℓ⁻¹)
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le (mul_nonneg hl.le hb)).mp
  rw [zero_div,div_inv_eq_mul,mul_comm B ℓ] at v
  simpa only [div_eq_inv_mul] using v

/-- The left side of (116) with V₀ still on the test. -/
theorem forward_lag_read (p : 0<ν) (hl : 0<ℓ) (hb : 0≤B)
    (f : C(PacketPoint,ℂ)) {ψ : ℝ → ℂ} (cp : Continuous ψ)
    (sp : tsupport ψ ⊆ Ioo 0 (ℓ*B)) {h : ℝ → H} (ch : ContinuousOn h (Ici 0)) (h0 : h 0=0) :
    let u := fun t => (∫ x,f x*h t x ∂μ)-zeroCollisionPair ν ℓ t f
    let k := fun t => ∫ w in Ioc 0 t,responsePair (forwardClass ν f (w/ℓ)) (jointCollision p (h (t-w)))
    let l := fun t => ψ t*(u t+k t)
    IntegrableOn l (Ioc 0 (ℓ*B)) ∧
      (∫ t in Ioc 0 (ℓ*B),l t)=(∫ t in Ioc 0 (ℓ*B),ψ t*u t)+
       (∫ w in Ioc 0 (ℓ*B),∫ b in Ioc 0 (ℓ*B),
         ψ (w+b)*responsePair (forwardClass ν f (w/ℓ)) (jointCollision p (h b))) := by
  intro u k l
  have ht := mul_nonneg hl.le hb
  have c : ContinuousOn (fun b => jointCollision p (h b)) (Ici 0) :=
    (jointCollision p).continuous.comp_continuousOn ch
  obtain ⟨i,e⟩ := packet_lag_change ht cp sp (kinetic_forward_integrable p hl hb f) c
    (by rw [h0,map_zero])
  have q : ContinuousOn (fun t => ∫ x,f x*h t x ∂μ) (Ici 0) := by
    have eq (t) : (∫ x,f x*h t x ∂μ)=responsePair ((response_test_mem f).toLp _) (h t) := by
      apply integral_congr_ae
      filter_upwards [(response_test_mem f).coeFn_toLp] with x d
      rw [d]
    simp_rw [eq]
    exact response_pair_cont.comp_continuousOn (continuousOn_const.prodMk ch)
  have j : IntegrableOn (fun t => ψ t*u t) (Ioc 0 (ℓ*B)) := by
    have a : IntegrableOn (fun t => ψ t*(∫ x,f x*h t x ∂μ)) (Icc 0 (ℓ*B)) :=
      ((cp.continuousOn.mul q).mono (Icc_subset_Ici_self : Icc 0 (ℓ*B) ⊆ Ici 0)).integrableOn_compact
        isCompact_Icc
    simp only [u,mul_sub]
    exact (a.mono_set Ioc_subset_Icc_self).sub
      (zero_collision_pair_integrable p f.continuous cp.integrableOn_Ioc)
  have v : l=(fun t => ψ t*u t)+(fun t => ψ t*k t) := by
    funext t
    exact mul_add _ _ _
  rw [v,integral_add' j i,e]
  exact ⟨j.add i,rfl⟩

end
end SlabHeat3D
