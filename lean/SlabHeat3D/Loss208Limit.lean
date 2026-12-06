import SlabHeat3D.Loss208Permute
import SlabHeat3D.Loss208Regular
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

open scoped Real NNReal ENNReal ComplexConjugate
variable {ν : ℝ} (p : 0<ν)
local notation "ρ" => (regularResonance ν p : Measure FreeWaves)
variable {f : SlabWave → ℂ}

include p in
private theorem off208 (c : Continuous f) {s : Signs208} (hs : signs208 s ∉ twoPairs) :
    Tendsto (fun u => width208 ν f u s) (𝓝[>] 0) (𝓝 0) := by
  have n := unbalanced_phase_ne p hs
  have a := ((wave_phase_cont ν 0 (signs208 s)).pow 2).inv₀ (fun k => pow_ne_zero _ (n k))
  obtain ⟨B,b⟩ := isCompact_univ.exists_bound_of_continuousOn a.continuousOn
  obtain ⟨K,d⟩ := isCompact_univ.exists_bound_of_continuousOn (weight_cont208 p c).continuousOn
  have z : Tendsto (fun u : ℝ => u*B*K) (𝓝[>] 0) (𝓝 0) := by
    simpa using (((continuous_id.mul continuous_const).mul continuous_const :
      Continuous (fun u : ℝ => u*B*K)).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ)))
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ z
  filter_upwards [self_mem_nhdsWithin] with u (hu : 0<u)
  have e (k) : ‖(resonanceKernel u (wavePhase ν 0 k (signs208 s)):ℂ)*weight208 ν f k‖≤u*B*K := by
    have r : resonanceKernel u (wavePhase ν 0 k (signs208 s))≤u*B := by
      rw [resonanceKernel,div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left
        ((inv_anti₀ (sq_pos_of_ne_zero (n k)) (le_add_of_nonneg_left (sq_nonneg u))).trans
          ((le_abs_self _).trans (b k trivial))) hu.le
    have y : 0≤resonanceKernel u (wavePhase ν 0 k (signs208 s)) := by unfold resonanceKernel; positivity
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg y]
    exact mul_le_mul r (d k trivial) (norm_nonneg _) (y.trans r)
  simpa [width208] using norm_integral_le_of_norm_le_const (μ:=freeLaw) (Eventually.of_forall e)

include p in
/-- Strict subadditivity eliminates five signs. The three others give
the same regular measure, including the normalization of the Poisson kernel. -/
theorem width_limit208 (c : Continuous f) :
    Tendsto (fun u => (3/8:ℂ)*∑ s,width208 ν f u s) (𝓝[>] 0)
      (𝓝 ((9*(π:ℂ)/8)*(∫ k,marginal208 ν f k ∂ρ))) := by
  let l := (π:ℂ)*(∫ k,marginal208 ν f k ∂ρ)
  have h (s : Signs208) : Tendsto (fun u => width208 ν f u s) (𝓝[>] 0)
      (𝓝 (if signs208 s ∈ twoPairs then l else 0)) := by
    split
    next hs =>
      have e : s=(true,false,false) ∨ s=(false,true,false) ∨ s=(false,false,true) :=
        (show ∀ t : Signs208,signs208 t ∈ twoPairs →
          t=(true,false,false) ∨ t=(false,true,false) ∨ t=(false,false,true) by decide) s hs
      apply (aligned_limit208 p c).congr'
      exact Eventually.of_forall fun u => by
        rcases e with rfl|rfl|rfl
        · rfl
        · exact (three_equal208 ν u f).1.symm
        · exact (three_equal208 ν u f).2.symm
    next hs => exact off208 p c hs
  have z := (tendsto_finset_sum univ (fun s _ => h s)).const_mul (3/8:ℂ)
  have e : (∑ s : Signs208,if signs208 s ∈ twoPairs then l else 0)=3*l := by
    simp only [Fintype.sum_prod_type,Fintype.sum_bool]
    norm_num [show signs208 (true,false,false) ∈ twoPairs by decide,
      show signs208 (false,true,false) ∈ twoPairs by decide,
      show signs208 (false,false,true) ∈ twoPairs by decide,
      show signs208 (true,true,false) ∉ twoPairs by decide,
      show signs208 (true,true,true) ∉ twoPairs by decide,
      show signs208 (true,false,true) ∉ twoPairs by decide,
      show signs208 (false,true,true) ∉ twoPairs by decide,
      show signs208 (false,false,false) ∉ twoPairs by decide]
    ring
  rw [e,show (3/8:ℂ)*(3*l)=9*(π:ℂ)/8*(∫ k,marginal208 ν f k ∂ρ) by unfold l; ring] at z
  exact z

end
end SlabHeat3D.EulerSum
