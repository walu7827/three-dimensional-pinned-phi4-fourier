import SlabHeat3D.M6RayFiber
import SlabHeat3D.M6Laplace

/-! # M6, R27 §4: the transformed ray semigroup acts by the ray integral

For real measurable `G` with complexification `g∈L²`, the operator `Û=∫_0^∞e^{-αs}U(s/ℓ)ds`
of K3 acts by the pointwise ray integral: `Ûg=𝓡G` almost everywhere. The proof tests
against indicators and swaps the two integrals. In particular `𝓡G∈L²`.
-/

namespace SlabHeat3D
open MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal InnerProductSpace
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1200000
local notation "μ" => cellLaw.prod waveLaw
local notation "P" => Measure.restrict (volume : Measure ℝ) (Ioi 0)
local notation "H" => Lp ℂ 2 (cellLaw.prod waveLaw)
variable {ν ℓ α : ℝ}

theorem real_integrable_of_lp {G : PacketPoint → ℝ} (g : H) (hg : ⇑g =ᵐ[μ] fun x => (G x:ℂ)) :
    Integrable G μ := by
  have h1 : Integrable (fun x => (G x:ℂ)) μ := ((Lp.memLp g).integrable one_le_two).congr hg
  simpa using h1.re

/-- **(R1)** `Ûg=𝓡G` almost everywhere. -/
theorem ray_laplace_real (p : 0<ν) (hl : 0<ℓ) (hα : 0<α) {G : PacketPoint → ℝ}
    (hm : Measurable G) (g : H) (hg : ⇑g =ᵐ[μ] fun x => (G x:ℂ)) :
    ⇑(rayLaplace p ℓ hα g) =ᵐ[μ] fun x => (rayInt ν ℓ α G x:ℂ) := by
  have hi := real_integrable_of_lp g hg
  have Fc : Integrable (fun q : PacketPoint × ℝ => (rayIntegrand ν ℓ α G q.1 q.2:ℂ))
      (Measure.prod μ P) := (ray_integrand_prod p hl hα hm hi).ofReal
  have eI : ∀ x, (∫ t in Ioi 0, (rayIntegrand ν ℓ α G x t:ℂ))=(rayInt ν ℓ α G x:ℂ) :=
    fun x => integral_complex_ofReal
  have i2 : Integrable (fun x => (rayInt ν ℓ α G x:ℂ)) μ := by
    have := Fc.integral_prod_left
    exact this.congr (ae_of_all _ fun x => eI x)
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (fun s _ _ => ((Lp.memLp _).integrable one_le_two).integrableOn)
    (fun s _ _ => i2.integrableOn) (fun s hs hμs => ?_)
  rw [← L2.inner_indicatorConstLp_one hs hμs.ne, ray_laplace_apply,
    ← integral_inner (ray_laplace_integrable p ℓ hα g)]
  have step : ∀ t ∈ Ioi (0:ℝ), ⟪indicatorConstLp 2 hs hμs.ne (1:ℂ),
      decay α t • rayTransport p false (t/ℓ) g⟫_ℂ=∫ x in s, (rayIntegrand ν ℓ α G x t:ℂ) ∂μ := by
    intro t ht
    have ha : 0 ≤ t/ℓ := div_nonneg (le_of_lt ht) hl.le
    rw [L2.inner_indicatorConstLp_one]
    apply integral_congr_ae
    have m := slab_ray_law p ha false
    have hr : (fun x => g (slabRay ν false (t/ℓ) x)) =ᵐ[μ]
        fun x => (G (slabRay ν false (t/ℓ) x):ℂ) := m.quasiMeasurePreserving.ae_eq hg
    filter_upwards [ae_restrict_of_ae (Lp.coeFn_smul (decay α t) (rayTransport p false (t/ℓ) g)),
      ae_restrict_of_ae (ray_transport_ae p false ha g), ae_restrict_of_ae hr] with x e1 e2 e3
    rw [e1, Pi.smul_apply, e2, e3, smul_eq_mul]
    simp only [rayIntegrand, decay, Complex.ofReal_mul]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi step]
  rw [setIntegral_congr_fun hs (fun x _ => (eI x).symm)]
  have hint : Integrable (Function.uncurry fun x t => (rayIntegrand ν ℓ α G x t:ℂ))
      (Measure.prod (Measure.restrict μ s) P) := by
    rw [Measure.restrict_prod_eq_prod_univ]; exact Fc.restrict
  exact (integral_integral_swap hint).symm

/-- `𝓡G∈L²`. -/
theorem ray_int_memLp (p : 0<ν) (hl : 0<ℓ) (hα : 0<α) {G : PacketPoint → ℝ}
    (hm : Measurable G) (g : H) (hg : ⇑g =ᵐ[μ] fun x => (G x:ℂ)) :
    MemLp (rayInt ν ℓ α G) 2 μ := by
  have h := (Lp.memLp (rayLaplace p ℓ hα g)).ae_eq (ray_laplace_real p hl hα hm g hg)
  simpa using h.re

end
end SlabHeat3D
