import SlabHeat3D.KickProductMoments
import SlabHeat3D.KickWindowDomination

namespace SlabHeat3D
open MeasureTheory ProbabilityTheory Filter Set Function
open scoped NNReal Topology
noncomputable section
variable {n M : ℕ} [NeZero M]

def frozenKickQuot (f : Phase n M → ℝ) (d t : ℝ) (p : Phase n M × (BathPort M → ℝ)) :=
  let v := scaledPortKick (portAmp d) p.2
  (f (p.1+Real.sqrt t • v)-f p.1-Real.sqrt t*(fderiv ℝ f p.1 v))/t

def frozenKickHessian (f : Phase n M → ℝ) (d : ℝ) (p : Phase n M × (BathPort M → ℝ)) :=
  let v := scaledPortKick (portAmp d) p.2
  fderiv ℝ (fun y => fderiv ℝ f y v) p.1 v/2

variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε)
include hν hg hε
local notation "G" => gibbs n M ν g ε
local notation "μ" => Measure.prod (gibbs n M ν g ε) (reservoirNormals M)

/-- A genuine L² dominating function for both the normalized compensated
pure-bath increment and its directional Hessian, for the original product law. -/
theorem physical_kick_product_envelope {f : Phase n M → ℝ} (hf : HasTemperateGrowth f) (d : ℝ) :
    (∀ t,Measurable (frozenKickQuot f d t)) ∧ Measurable (frozenKickHessian f d) ∧
    ∃ B : Phase n M × (BathPort M → ℝ) → ℝ, MemLp B 2 μ ∧
      (∀ p,|frozenKickHessian f d p|≤B p) ∧ ∀ p t,t ∈ Ioc (0:ℝ) 1 → |frozenKickQuot f d t p|≤B p := by
  let V := scaledPortKick (n:=n) (M:=M) (portAmp d)
  let Q := frozenKickQuot f d
  let H := frozenKickHessian f d
  have hv : Continuous V := by
    apply continuous_const.prodMk; apply continuous_pi; intro j
    dsimp only [V,scaledPortKick]; split_ifs <;> fun_prop
  have hq (t) : Measurable (Q t) := by
    dsimp only [Q,frozenKickQuot]
    have hD := ((hf.1.continuous_fderiv (by simp)).comp (continuous_fst (X:=Phase n M) (Y:=BathPort M → ℝ))).clm_apply (hv.comp continuous_snd)
    exact ((((hf.1.continuous.comp (continuous_fst.add (continuous_const.smul (hv.comp continuous_snd)))).sub
      (hf.1.continuous.comp continuous_fst)).sub (continuous_const.mul hD)).div_const t).measurable
  have lim (p) : Tendsto (fun t => Q t p) (𝓝[>] (0:ℝ)) (𝓝 (H p)) :=
    physical_frozen_kick_pointwise hf p.1 d p.2
  have hH : Measurable H := measurable_of_tendsto_metrizable' _ hq (tendsto_pi_nhds.mpr lim)
  obtain ⟨k,C,hC,h⟩ := physical_kick_polynomial_bound hf
  let B := fun p : Phase n M × (BathPort M → ℝ) => C*(1+‖p.1‖)^k*(1+‖V p.2‖)^(k+2)
  have hi : Integrable (fun p => (B p)^2) μ := by
    have hx := gibbs_phase_norm_moment (n:=n) (M:=M) hν hg hε (k*2)
    have hw := port_kick_norm_moment (n:=n) (M:=M) d ((k+2)*2)
    apply ((hx.mul_prod hw).const_mul (C^2)).congr; apply ae_of_all; intro p
    dsimp only [B,V]; rw [pow_mul,pow_mul]; ring
  have win : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioc (0:ℝ) 1 := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0:ℝ)<1 by norm_num))] with t ht ht'
    exact ⟨ht,le_of_lt ht'⟩
  have bq (p) (t : ℝ) (ht : t ∈ Ioc (0:ℝ) 1) : |Q t p|≤B p := h p.1 (V p.2) t ht
  have bh (p) : |H p|≤B p := le_of_tendsto (lim p).abs (win.mono (fun t ht => bq p t ht))
  have hB : Measurable B := by dsimp only [B]; fun_prop
  exact ⟨hq,hH,B,(memLp_two_iff_integrable_sq hB.aestronglyMeasurable).mpr hi,bh,bq⟩

/-- On the Gibbs and Gaussian product coupling, the squared error of the
compensated pure-bath quotient is integrable and tends to zero. -/
theorem physical_kick_product_mean_square {f : Phase n M → ℝ} (hf : HasTemperateGrowth f) (d : ℝ) :
    Tendsto (fun t : ℝ => ∫ p,(frozenKickQuot f d t p-frozenKickHessian f d p)^2 ∂μ)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  let Q := frozenKickQuot f d
  let H := frozenKickHessian f d
  have lim (p) : Tendsto (fun t => Q t p) (𝓝[>] (0:ℝ)) (𝓝 (H p)) :=
    physical_frozen_kick_pointwise hf p.1 d p.2
  obtain ⟨hq,hH,B,hB,bh,bq⟩ := physical_kick_product_envelope hν hg hε hf d
  have win : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioc (0:ℝ) 1 := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0:ℝ)<1 by norm_num))] with t ht ht'
    exact ⟨ht,le_of_lt ht'⟩
  have he : Tendsto (fun t => ∫ p,(Q t p-H p)^2 ∂μ) (𝓝[>] (0:ℝ)) (𝓝 (∫ _p, (0:ℝ) ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun p => 4*(B p)^2) _ _ (hB.integrable_sq.const_mul 4)
    · exact ae_of_all _ (fun p => by simpa using ((lim p).sub_const (H p)).pow 2)
    · exact Eventually.of_forall (fun t => (((hq t).sub hH).pow_const 2).aestronglyMeasurable)
    · filter_upwards [win] with t ht; apply ae_of_all; intro p
      have hh : |Q t p-H p|≤2*B p := (abs_sub _ _).trans ((add_le_add (bq p t ht) (bh p)).trans_eq (by ring))
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hs := pow_le_pow_left₀ (abs_nonneg _) hh 2
      rw [sq_abs] at hs; linarith
  simpa only [integral_zero] using he

end
end SlabHeat3D
