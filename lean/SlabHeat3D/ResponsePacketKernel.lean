import SlabHeat3D.ResponseFourierDual
import SlabHeat3D.ResponseShift
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal Matrix SchwartzMap InnerProductSpace ComplexConjugate Interval ContDiff
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000

variable {ν ℓ B : ℝ}
variable {n M : ℕ} [NeZero M]
local notation "H" => Lp ℂ 2 (cellLaw.prod waveLaw)
local notation "N" => Fin (n+1)
variable {e : ℝ} (p : 0<ν) (he : 0≤e) (s : 3*e<ν^4) (hn : 0<n)

/-- The two time integrations in R13 (116), before identifying the transported
symbol Y a = A₃ V₀(ℓa)g. The frequency integral acts on a Bochner integral. -/
theorem response_packet_kernel (hl : 0<ℓ) (hb : 0≤B) {u : N → ℂ} (hu : cMass u=1)
    {ψ : ℝ → ℂ} (cp : ContDiff ℝ ∞ ψ) (sp : tsupport ψ ⊆ Ioo 0 (ℓ*B))
    {β : 𝓢(ℝ,ℂ)} (inv : ∀ t,0≤t → (∫ η,β η*portPhase η t)=sourceTimeTest ℓ B ψ t)
    {Y : ℝ → H} (iY : IntegrableOn Y (Ioc 0 B)) :
    let v := responseVelocity (M:=M) (ℓ:=ℓ) p he s u
    let h := responseVector (M:=M) p he s hn hl hu
    let x := fun η => β η*responseTransform ℓ B η v (∫ a in Ioc 0 B,portPhase η a • Y a)
    let y := fun a => ∫ b in Ioc 0 (ℓ*B),ψ (ℓ*a+b)*responsePair (Y a) (h b)
    Integrable x ∧ IntegrableOn y (Ioc 0 B) ∧ (∫ η,x η)=∫ a in Ioc 0 B,y a := by
  intro v h x y
  let L := responseFourierDual (M:=M) (ℓ:=ℓ) p he s u B
  have c : Continuous L := response_fourier_dual_cont p he s hn u B
  have e : ∀ η f,L η f=responseTransform ℓ B η v f :=
    fun η => response_fourier_dual_apply p he s hn u B η
  let F := fun η a => β η*portPhase η a*L η (Y a)
  change Integrable Y (volume.restrict (Ioc 0 B)) at iY
  have i : Integrable (Function.uncurry F) (volume.prod (volume.restrict (Ioc 0 B))) := by
    apply ((β.integrable.norm.mul_prod iY.norm).mul_const (shortSourceCost ν B*Real.sqrt 2)).mono'
    · have ev : Continuous (fun z : (H →L[ℂ] ℂ) × H => z.1 z.2) :=
        continuous_fst.clm_apply continuous_snd
      have cy := iY.aestronglyMeasurable.comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_snd (μ:=(volume : Measure ℝ)))
      have w : Continuous (fun z : ℝ × ℝ => β z.1*portPhase z.1 z.2) := by
        unfold portPhase
        fun_prop
      exact w.aestronglyMeasurable.mul (ev.comp_aestronglyMeasurable
        ((c.comp continuous_fst).aestronglyMeasurable.prodMk cy))
    · apply ae_of_all
      rintro ⟨η,a⟩
      change ‖β η*portPhase η a*L η (Y a)‖≤‖β η‖*‖Y a‖*_
      rw [norm_mul,norm_mul,port_phase_unit,mul_one]
      exact (mul_le_mul_of_nonneg_left
        (response_fourier_dual_bound p he s hn hl hb hu η (Y a)) (norm_nonneg (β η))).trans_eq
          (by ring)
  have left (η) : (∫ a in Ioc 0 B,F η a)=x η := by
    have iy : Integrable (fun a => portPhase η a • Y a) (volume.restrict (Ioc 0 B)) :=
      iY.bdd_smul 1 (phase_cont η).aestronglyMeasurable (ae_of_all _ fun a => (port_phase_unit η a).le)
    unfold x
    rw [←e,←(L η).integral_comp_comm iy,←integral_const_mul]
    simp only [F,map_smul,smul_eq_mul,mul_assoc]
  have right : (fun a => ∫ η,F η a) =ᵐ[volume.restrict (Ioc 0 B)] y := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with a ha
    unfold F
    simp_rw [e]
    exact (response_shift p he s hn hl hb hu cp sp inv ha.1.le (Y a)).2
  exact ⟨i.integral_prod_left.congr (ae_of_all _ left),i.integral_prod_right.congr right,
    (integral_congr_ae (ae_of_all _ left)).symm.trans
      ((integral_integral_swap (f:=F) i).trans (integral_congr_ae right))⟩

end
end SlabHeat3D
