import SlabHeat3D.MixedTripleIntegral
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter
open scoped Matrix ComplexConjugate Topology Interval
open PacketTopology ProbabilityTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 8192

variable {n M k : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Root" => Matrix S S ℝ
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one he hs
variable {R : ℝ}
local notation "μ" => volume.restrict (Icc (0:ℝ) R)

variable (e : Site n M ≃ Site n M) (y : Site n M → Site n M) (c : Bool)
local notation "A₀" => lagRow44 U false ∘ e
local notation "Y₀" => lagRow44 U c ∘ y
local notation "F₀" => mixedFeature U (A₀) (Y₀)
variable {C : ℝ}
local notation "cost" => 26*(mixedCost44 ν C*(1/ν^2)^2)
def mixedSignal (F : S → J × J × J → ℝ → ℝ) (b : S → ℝ → ℂ) (x : J × J × J) (s : ℝ) :=
  ∑ i,(F i x s:ℂ)*b i s

theorem mixed_signal_integrable (B : Root) (A Y : S → J → ℝ) {b : Site n M → ℝ → ℂ}
    (hb : ∀ i,MemLp (b i) 2 μ) (x : J × J × J) : Integrable (mixedSignal (mixedFeature B A Y) b x) μ := by
  apply integrable_finset_sum; intro i _
  exact IntegrableOn.continuousOn_mul (Complex.continuous_ofReal.comp
    (mixed_feature_cont B A Y i x)).continuousOn ((hb i).integrable (by norm_num)) isCompact_Icc

theorem mixed_complex_bound (hR : 0<R) (hc : 0<C)
    (decay : ∀ t ∈ Icc (0:ℝ) R,positionMaximum U U⁻¹ t≤C*(1+t)^(-((7:ℝ)/6)))
    {b : Site n M → ℝ → ℂ} (hb : ∀ i,MemLp (b i) 2 μ) :
    cMass (fun x => ∫ s,mixedSignal (F₀) b x s ∂μ)≤
      (cost)*(∫ s,cMass (fun i => b i s) ∂μ) := by
  have re (i : S) : MemLp (fun s => (b i s).re) 2 μ := (hb i).re
  have im (i : S) : MemLp (fun s => (b i s).im) 2 μ := (hb i).im
  have er (x : J × J × J) :
      (∫ s,mixedSignal (F₀) b x s ∂μ).re =
        ∫ s,weightedFeature (fun i t => (b i t).re) (F₀) x s ∂μ := by
    change Complex.reCLM _=_
    rw [←Complex.reCLM.integral_comp_comm (mixed_signal_integrable U (A₀) (Y₀) hb x)]
    apply integral_congr_ae; filter_upwards with s
    change (mixedSignal (F₀) b x s).re=_
    simp only [mixedSignal,Complex.re_sum,Complex.re_ofReal_mul,weightedFeature]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  have ei (x : J × J × J) :
      (∫ s,mixedSignal (F₀) b x s ∂μ).im =
        ∫ s,weightedFeature (fun i t => (b i t).im) (F₀) x s ∂μ := by
    change Complex.imCLM _=_
    rw [←Complex.imCLM.integral_comp_comm (mixed_signal_integrable U (A₀) (Y₀) hb x)]
    apply integral_congr_ae; filter_upwards with s
    change (mixedSignal (F₀) b x s).im=_
    simp only [mixedSignal,Complex.im_sum,Complex.im_ofReal_mul,weightedFeature]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  simp only [c_mass_parts,legMass,er,ei]
  rw [integral_add (integrable_finset_sum _ (fun i _ => (re i).integrable_sq))
    (integrable_finset_sum _ (fun i _ => (im i).integrable_sq)),mul_add]
  exact add_le_add (mixed_real_bound hν he hs e y c hR hc decay re)
    (mixed_real_bound hν he hs e y c hR hc decay im)
variable {X : Type*} [Fintype X]
theorem mixed_free_bound (hR : 0<R) (hc : 0<C)
    (decay : ∀ t ∈ Icc (0:ℝ) R,positionMaximum U U⁻¹ t≤C*(1+t)^(-((7:ℝ)/6)))
    {b : X → Site n M → ℝ → ℂ} (hb : ∀ v i,MemLp (b v i) 2 μ) :
    (∑ v,cMass (fun x => ∫ s,mixedSignal (F₀) (b v) x s ∂μ))≤
      (cost)*(∫ s,∑ v,cMass (fun i => b v i s) ∂μ) := by
  rw [integral_finset_sum _ (fun v _ => signal_energy_integrable hb v),mul_sum]
  exact sum_le_sum fun v _ => mixed_complex_bound hν he hs e y c hR hc decay (hb v)

end
end SlabHeat3D.EulerSum
