import SlabHeat3D.GibbsPositions
import Mathlib.Analysis.Distribution.TemperateGrowth

namespace SlabHeat3D
open MeasureTheory
open scoped ContDiff BigOperators
noncomputable section
variable {n M : ℕ} [NeZero M]

theorem phase_position_temperate (i : Site n M) :
    Function.HasTemperateGrowth (fun x : Phase n M => x.1 i) :=
  ((ContinuousLinearMap.proj (R:=ℝ) i).comp (ContinuousLinearMap.fst ℝ (Field n M) (Field n M))).hasTemperateGrowth
theorem phase_momentum_temperate (i : Site n M) :
    Function.HasTemperateGrowth (fun x : Phase n M => x.2 i) :=
  ((ContinuousLinearMap.proj (R:=ℝ) i).comp (ContinuousLinearMap.snd ℝ (Field n M) (Field n M))).hasTemperateGrowth
attribute [local fun_prop] phase_position_temperate phase_momentum_temperate

theorem phase_energy_temperate (ν g ε : ℝ) :
    Function.HasTemperateGrowth (energy (n:=n) (M:=M) ν g ε) := by
  unfold energy hamiltonian potential
  simp only [div_eq_mul_inv]
  fun_prop

theorem phase_direction_temperate {f : Phase n M → ℝ} (hf : Function.HasTemperateGrowth f) (v : Phase n M) :
    Function.HasTemperateGrowth (fun x => fderiv ℝ f x v) := by
  have hd : Function.HasTemperateGrowth (fderiv ℝ f) := by
    refine ⟨hf.1.fderiv_right (m:=∞) (by simp),?_⟩
    intro k
    obtain ⟨l,C,h⟩ := hf.2 (k+1)
    exact ⟨l,C,fun x => (norm_iteratedFDeriv_fderiv (𝕜:=ℝ)).trans_le (h x)⟩
  exact ((ContinuousLinearMap.apply ℝ ℝ v).hasTemperateGrowth).comp hd

variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε)
include hν hg hε

/-- Smooth tests of polynomial growth, and their derivatives of any fixed
order, can be integrated against the original interacting weight. -/
theorem physical_temperate_integrable {f : Phase n M → ℝ} (hf : Function.HasTemperateGrowth f) :
    Integrable f (gibbs n M ν g ε) ∧ Integrable (fun x : Phase n M => weight ν g ε x.1 x.2*f x) := by
  let H := energy (n:=n) (M:=M) ν g ε
  let K := 1+1/ν
  have hK : 0≤K := by unfold K; positivity
  have hH (x : Phase n M) : 0≤H x := by apply le_trans _ (energy_coercive ν hg hε x); positivity
  have hb (x : Phase n M) : ‖x‖≤K*(1+H x) := by
    have h := phase_norm_of_energy_le hν hg hε (x:=x) (le_refl (H x))
    have hs : Real.sqrt (2*H x)≤1+H x := Real.sqrt_le_iff.mpr ⟨by positivity [hH x],by nlinarith only [sq_nonneg (H x)]⟩
    apply h.trans (max_le _ _)
    · apply (div_le_div_of_nonneg_right hs hν.le).trans
      dsimp only [K]; rw [add_mul,one_mul,one_div,mul_comm ν⁻¹,←div_eq_mul_inv]
      exact le_add_of_nonneg_left (by positivity [hH x])
    · apply hs.trans; dsimp [K]; rw [add_mul,one_mul]; exact le_add_of_nonneg_right (by positivity [hH x])
  obtain ⟨k,C,hC,h⟩ := hf.norm_iteratedFDeriv_le_uniform 0
  have hi : Integrable (fun x : Phase n M => weight ν g ε x.1 x.2*f x) := by
    apply weighted_poly_integrable hν hg hε hf.1.continuous.measurable (C:=C*(1+K)^k) (by positivity) k
    intro x
    have hw : |f x|≤C*(1+‖x‖)^k := by simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs] using h 0 le_rfl x
    apply hw.trans
    have hl : 1+‖x‖≤(1+K)*(1+H x) := by linarith only [hb x,hH x]
    have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hl k) hC
    simpa only [mul_pow,mul_assoc] using hh
  refine ⟨?_,hi⟩
  let Z := partition n M ν g ε
  have hZ := partition_pos (n:=n) (M:=M) hν hg hε
  have hm := (weight_continuous (n:=n) (M:=M) ν g ε).div_const Z
  rw [gibbs,integrable_withDensity_iff_integrable_smul' hm.measurable.ennreal_ofReal (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  apply (hi.div_const Z).congr; apply ae_of_all; intro x
  change weight ν g ε x.1 x.2*f x/Z=(ENNReal.ofReal (weight ν g ε x.1 x.2/Z)).toReal • f x
  have hb0 : 0≤weight ν g ε x.1 x.2/Z := div_nonneg (Real.exp_pos _).le hZ.le
  rw [ENNReal.toReal_ofReal hb0,smul_eq_mul]
  change weight ν g ε x.1 x.2*f x/Z=weight ν g ε x.1 x.2/Z*f x
  ring

end
end SlabHeat3D
