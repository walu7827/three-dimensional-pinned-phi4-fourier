import SlabHeat3D.M4RetTri

/-!
# M4: the weighted return, removal of the width

dressed.tex, proof of le:lambda: "expanding the cosines gives eight sign patterns of weight `1/8`
… By strict subadditivity only the three patterns with two plus signs and one minus sign can
resonate; reversing the momentum of the minus leg gives the constraint. The removal of the width …
applies to the same positive measure with bounded continuous weight." This file carries out these
steps for an arbitrary continuous weight `A` on the free waves (generalizing `off208`,
`three_equal208` and `aligned_limit208`, which are stated for the weight of `λ`). Since the weight
need not be symmetric, the three resonant patterns are kept separately.
-/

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

open private width_factor from SlabHeat3D.CollisionWidth
open private swapLast last_twice last_law from SlabHeat3D.Loss208Permute

/-- The width of one sign pattern for a general weight. -/
def widthA (ν : ℝ) (A : FreeWaves → ℂ) (u : ℝ) (s : Signs208) :=
  ∫ k,(resonanceKernel u (wavePhase ν 0 k (signs208 s)):ℂ)*A k ∂freeLaw

variable {A : FreeWaves → ℂ}

include p in
theorem offA (c : Continuous A) {s : Signs208} (hs : signs208 s ∉ twoPairs) :
    Tendsto (fun u => widthA ν A u s) (𝓝[>] 0) (𝓝 0) := by
  have n := unbalanced_phase_ne p hs
  have a := ((wave_phase_cont ν 0 (signs208 s)).pow 2).inv₀ (fun k => pow_ne_zero _ (n k))
  obtain ⟨B,b⟩ := isCompact_univ.exists_bound_of_continuousOn a.continuousOn
  obtain ⟨K,d⟩ := isCompact_univ.exists_bound_of_continuousOn c.continuousOn
  have z : Tendsto (fun u : ℝ => u*B*K) (𝓝[>] 0) (𝓝 0) := by
    simpa using (((continuous_id.mul continuous_const).mul continuous_const :
      Continuous (fun u : ℝ => u*B*K)).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ)))
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ z
  filter_upwards [self_mem_nhdsWithin] with u (hu : 0<u)
  have e (k) : ‖(resonanceKernel u (wavePhase ν 0 k (signs208 s)):ℂ)*A k‖≤u*B*K := by
    have r : resonanceKernel u (wavePhase ν 0 k (signs208 s))≤u*B := by
      rw [resonanceKernel,div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left
        ((inv_anti₀ (sq_pos_of_ne_zero (n k)) (le_add_of_nonneg_left (sq_nonneg u))).trans
          ((le_abs_self _).trans (b k trivial))) hu.le
    have y : 0≤resonanceKernel u (wavePhase ν 0 k (signs208 s)) := by unfold resonanceKernel; positivity
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg y]
    exact mul_le_mul r (d k trivial) (norm_nonneg _) (y.trans r)
  simpa [widthA] using norm_integral_le_of_norm_le_const (μ:=freeLaw) (Eventually.of_forall e)

include p in
theorem alignedA (c : Continuous A) :
    Tendsto (fun u => widthA ν A u (true,false,false)) (𝓝[>] 0)
      (𝓝 ((π:ℂ)*(∫ k,A (invertThird k) ∂ρ))) := by
  have a : Continuous (A ∘ invertThird) := c.comp (by unfold invertThird; fun_prop)
  apply ((regular_test208 p a).const_mul (π:ℂ)).congr'
  filter_upwards [self_mem_nhdsWithin] with u (hu : 0<u)
  have t : Function.Involutive invertThird := fun k => by simp [invertThird]
  unfold widthA
  rw [←bare_free_change _ t invert_third_law,resonanceMeasure,
    integral_withDensity_eq_integral_toReal_smul
      (resonance_density_cont ν hu).measurable.ennreal_ofReal
      (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)),←integral_const_mul]
  simp only [show signs208 (true,false,false)=collisionSigns from rfl,aligned_phase,
    width_factor,ENNReal.toReal_ofReal (resonance_density_nonneg ν hu _),Function.comp_apply,
    Complex.real_smul,mul_assoc]

/-- The swap of the two free inner waves. -/
def swapIn (k : FreeWaves) : FreeWaves := (k.1,k.2.2,k.2.1)

theorem swapIn_law : MeasurePreserving swapIn freeLaw freeLaw :=
  (MeasurePreserving.id waveLaw).prod Measure.measurePreserving_swap

theorem swapA (ν u : ℝ) (A : FreeWaves → ℂ) :
    widthA ν A u (false,true,false)=widthA ν (A ∘ swapIn) u (true,false,false) := by
  unfold widthA
  rw [←bare_free_change swapIn (fun _ => rfl) swapIn_law]
  apply integral_congr_ae
  filter_upwards with k
  simp [wavePhase,Fin.sum_univ_four,signs208,closedWaves,waveSign,swapIn,lastWave,
    add_comm,add_left_comm,add_assoc,mul_comm]

/-- The exchange of the second free wave with the dependent one. -/
def lastIn (k : FreeWaves) : FreeWaves := (k.1,k.2.1,lastWave k)

theorem lastIn_twice (k : FreeWaves) : lastWave (lastIn k)=k.2.2 := last_twice k

theorem lastIn_law : MeasurePreserving lastIn freeLaw freeLaw := last_law

theorem lastA (ν u : ℝ) (A : FreeWaves → ℂ) :
    widthA ν A u (false,false,true)=widthA ν (A ∘ lastIn) u (false,true,false) := by
  have t : Function.Involutive lastIn := fun k => Prod.ext rfl (Prod.ext rfl (lastIn_twice k))
  unfold widthA
  rw [←bare_free_change lastIn t lastIn_law]
  apply integral_congr_ae
  filter_upwards with k
  simp [wavePhase,Fin.sum_univ_four,signs208,closedWaves,waveSign,lastIn_twice]
  simp only [lastIn]
  left; ring_nf

theorem lastIn_cont : Continuous lastIn := by
  unfold lastIn; fun_prop

include p in
/-- **Removal of the width for a general weight**: `(3/8)∑_s` of the eight widths tends to
`(3π/8)∑` over the three resonant patterns. -/
theorem width_limitA (c : Continuous A) :
    Tendsto (fun u => (3/8:ℂ)*∑ s,widthA ν A u s) (𝓝[>] 0)
      (𝓝 ((3*(π:ℂ)/8)*((∫ k,A (invertThird k) ∂ρ)+(∫ k,A (swapIn (invertThird k)) ∂ρ)+
        ∫ k,A (lastIn (swapIn (invertThird k))) ∂ρ))) := by
  have l1 := alignedA p c
  have l2 : Tendsto (fun u => widthA ν A u (false,true,false)) (𝓝[>] 0)
      (𝓝 ((π:ℂ)*(∫ k,A (swapIn (invertThird k)) ∂ρ))) := by
    simp_rw [swapA]
    exact alignedA p (A:=A ∘ swapIn) (c.comp (by unfold swapIn; fun_prop))
  have l3 : Tendsto (fun u => widthA ν A u (false,false,true)) (𝓝[>] 0)
      (𝓝 ((π:ℂ)*(∫ k,A (lastIn (swapIn (invertThird k))) ∂ρ))) := by
    simp_rw [lastA,swapA]
    exact alignedA p (A:=A ∘ lastIn ∘ swapIn) ((c.comp lastIn_cont).comp (by unfold swapIn; fun_prop))
  have h (s : Signs208) (hs : signs208 s ∉ twoPairs) := offA p c hs
  have hsum : Tendsto (fun u => ∑ s : Signs208,widthA ν A u s) (𝓝[>] 0)
      (𝓝 ((π:ℂ)*(∫ k,A (invertThird k) ∂ρ)+(π:ℂ)*(∫ k,A (swapIn (invertThird k)) ∂ρ)+
        (π:ℂ)*(∫ k,A (lastIn (swapIn (invertThird k))) ∂ρ))) := by
    simp only [Fintype.sum_prod_type,Fintype.sum_bool]
    have z1 := h (true,true,true) (by decide)
    have z2 := h (true,true,false) (by decide)
    have z3 := h (true,false,true) (by decide)
    have z4 := h (false,true,true) (by decide)
    have z5 := h (false,false,false) (by decide)
    have := ((((((((z1.add z2).add z3).add l1).add z4).add l2).add l3).add z5))
    convert this using 1
    · funext u; ring
    · congr 1; ring
  convert hsum.const_mul (3/8:ℂ) using 2
  ring

end
end SlabHeat3D.EulerSum
