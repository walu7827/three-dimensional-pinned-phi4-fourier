import SlabHeat3D.SourceReturnClocks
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
local notation "B" => hartreePerturbation C
local notation "V" => (slabVolume n M:ℂ)
local notation "μ" => (fun T : ℝ => volume.restrict (Ioc 0 T))
local notation "R₁" => firstSourceClock W C ν ε
local notation "R₂" => secondSourceClock W C ν ε

include hν he hn in
theorem oscillatory_reads {T : ℝ} (ht : 0≤T) (ξ : ℝ) :
    ReadsPolys k (sourceRead (n:=n) (M:=M) ν 1 ε T ξ) where
  add := by
    intro f g hf hg
    have q := source_read_sub hν oneSpring he hn ξ ht
      (temperate_complex_mem hν oneSpring he (phase_polys_growth (Submodule.add_mem _ hf hg)))
      (temperate_complex_mem hν oneSpring he (phase_polys_growth hg))
    rw [add_sub_cancel_right] at q
    exact sub_eq_iff_eq_add.mp q.symm
  scale := fun _ z => source_read_smul T ξ z _

theorem first_frequency_bracket {T : ℝ} (ht : 0≤T) (ξ : ℝ) (f : Ph → ℂ) :
    (∫ u,portPhase ξ u*R₁ u f ∂μ T)/V=
      ∫ u in 0..T,portPhase ξ u*harmonicSourcePair ν ε W (B f) u := by
  rw [intervalIntegral.integral_of_le ht,←integral_div]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro u h
  simp only [firstSourceClock,max_eq_left h.1.le,harmonic_source_zero_time hν he hs,mul_div_assoc]

include hn in
/-- Integrate the true time v into S_eta, then the middle harmonic
time u into D_F. The volume divides the resulting bilinear bracket once. -/
theorem second_frequency_bracket {T : ℝ} (ht : 0≤T) (ξ : ℝ)
    {f : Ph → ℂ} (hf : f ∈ phasePolys n M k) :
    (∫ p,portPhase ξ (p.1+p.2)*R₂ p.1 p.2 f ∂(μ T).prod (μ T))/V=
      sourceRead ν 1 ε T ξ (duhamelForce W C T ξ f) := by
  have c : Continuous (fun p : ℝ × ℝ => portPhase ξ (p.1+p.2)*R₂ p.1 p.2 f) := ((phase_cont ξ).comp (continuous_fst.add continuous_snd)).mul
    (second_clock_cont hν he hs hn hf)
  have q := (duhamel_force_average hν he hs T ξ hf).2 _ (oscillatory_reads hν he hn ht ξ)
  rw [←q.2,integral_prod _ (clock_square_integrable c T),←integral_div]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro u h
  dsimp only
  have j := hartree_perturbation_degree C
    (harmonic_transition_lower hν oneSpring he hs h.1.le (hartree_perturbation_degree C hf)).2
  rw [source_read_time hν oneSpring he hn ξ ht
    (temperate_complex_mem hν oneSpring he (phase_polys_growth j)),
    intervalIntegral.integral_of_le ht,←mul_div_assoc,←integral_const_mul]
  simp only [secondSourceClock,max_eq_left h.1.le,source_phase_sum,mul_assoc]

end
end SlabHeat3D
