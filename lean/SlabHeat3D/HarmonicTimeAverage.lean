import SlabHeat3D.WickTimeAverage
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open scoped Interval ContDiff Matrix SchwartzMap
variable {n M k : ℕ} [NeZero M]
local notation "Ph" => Phase n M
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4) (hn : 0<n)
local notation "oneSpring" => (zero_le_one : (0:ℝ)≤1)
local notation "W" => hartreeEnergyRoot n M hν oneSpring he hs
local notation "C" => hartreeProfile n M hν oneSpring he hs
local notation "H" => harmonicTransition W
local notation "B" => hartreePerturbation C
local notation "μ" => (fun T : ℝ => volume.restrict (Ioc 0 T))

theorem harmonic_time_average (T ξ : ℝ) {f : Ph → ℂ} (hf : f ∈ phasePolys n M k) :
    ∃ p,PolynomialAverage k (μ T) (portPhase ξ) (fun u => H u f) p := by
  have a : ∀ᵐ u ∂μ T,0≤u :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ h => h.1.le
  refine wick_poly_induction hν he hs
    (p:=fun g => ∃ p,PolynomialAverage k (μ T) (portPhase ξ) (fun u => H u g) p)
    ?_ ?_ ?_ hf
  · rintro f g hf hg ⟨p,hp,b⟩ ⟨q,hq,c⟩
    refine ⟨p+q,Submodule.add_mem _ hp hq,fun R hr => ?_⟩
    obtain ⟨i,e⟩ := b R hr
    obtain ⟨j,l⟩ := c R hr
    have d : (fun u => portPhase ξ u*R (H u (f+g)))=ᵐ[μ T]
        fun u => portPhase ξ u*R (H u f)+portPhase ξ u*R (H u g) := by
      filter_upwards [a] with u h
      rw [((hr.harmonic hν he hs h).add hf hg),mul_add]
    exact ⟨(i.add j).congr d.symm,by rw [integral_congr_ae d,integral_add i j,e,l,hr.add hp hq]⟩
  · rintro z f hf ⟨p,hp,b⟩
    refine ⟨z • p,Submodule.smul_mem _ _ hp,fun R hr => ?_⟩
    obtain ⟨i,e⟩ := b R hr
    have d : (fun u => portPhase ξ u*R (H u (z • f)))=ᵐ[μ T]
        fun u => z*(portPhase ξ u*R (H u f)) := by
      filter_upwards [a] with u h
      rw [(hr.harmonic hν he hs h).scale hf,mul_left_comm]
    exact ⟨(i.const_mul z).congr d.symm,by rw [integral_congr_ae d,integral_const_mul,e,hr.scale hp]⟩
  · intro d hd K
    have i (j) : Integrable (fun u => propagateSlots W u K j) (μ T) :=
      (show Continuous (fun u => propagateSlots W u K j) from
        continuous_iff_continuousAt.mpr fun u => (propagate_label_deriv W K j u).continuousAt).integrableOn_Ioc
    exact ⟨_,wick_time_average hν he hs hd i
      (a.mono fun _ h => harmonic_wick_transition hν oneSpring he hs h K) ξ⟩

/-- D_F in R13 (110), with the full first force retained. -/
def duhamelForce (A : Matrix (Site n M) (Site n M) ℝ) (c : Field n M)
    (T ξ : ℝ) (f : Ph → ℂ) (x : Ph) :=
  ∫ u in Ioc 0 T,portPhase ξ u*hartreePerturbation c
    (harmonicTransition A u (hartreePerturbation c f)) x

theorem duhamel_force_average (T ξ : ℝ) {f : Ph → ℂ} (hf : f ∈ phasePolys n M k) :
    PolynomialAverage (k+2+2) (μ T) (portPhase ξ) (fun u => B (H u (B f)))
      (duhamelForce W C T ξ f) := by
  obtain ⟨p,hp,e⟩ := harmonic_time_average hν he hs T ξ (hartree_perturbation_degree C hf)
  have q : duhamelForce W C T ξ f=B p := by
    funext x
    have r : ReadsPolys (k+2+2) (fun g : Ph → ℂ => g x) :=
      ⟨fun _ _ => rfl,fun _ _ => rfl⟩
    exact (e _ (r.force C)).2
  rw [q]
  exact ⟨hartree_perturbation_degree C hp,fun _ hr => e _ (hr.force C)⟩

end
end SlabHeat3D
