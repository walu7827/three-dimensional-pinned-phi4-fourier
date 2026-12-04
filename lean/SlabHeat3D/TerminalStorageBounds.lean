import SlabHeat3D.PlaneFluctuation
import Mathlib.Analysis.Distribution.TemperateGrowth

namespace SlabHeat3D
open MeasureTheory Set
open scoped BigOperators
noncomputable section
variable {n M : ℕ} [NeZero M]

@[local fun_prop] private theorem temperate_pos_eval (i : Site n M) :
    Function.HasTemperateGrowth (fun x : Phase n M => x.1 i) :=
  ((ContinuousLinearMap.proj (R:=ℝ) i).comp
    (ContinuousLinearMap.fst ℝ (Field n M) (Field n M))).hasTemperateGrowth

@[local fun_prop] private theorem temperate_mom_eval (i : Site n M) :
    Function.HasTemperateGrowth (fun x : Phase n M => x.2 i) :=
  ((ContinuousLinearMap.proj (R:=ℝ) i).comp
    (ContinuousLinearMap.snd ℝ (Field n M) (Field n M))).hasTemperateGrowth

theorem planeStorage_temperate (ν g ε : ℝ) (j : Fin n) :
    Function.HasTemperateGrowth (planeStorage (M:=M) ν g ε j) := by
  unfold planeStorage layerPotential
  simp only [div_eq_mul_inv]
  fun_prop

private theorem phase_norm_on_energy_ball {ν g ε U : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε)
    (hU : 0≤U) (x : Phase n M) (hx : Real.sqrt (energy ν g ε x)≤U) :
    ‖x‖≤(Real.sqrt 2/ν+Real.sqrt 2)*U := by
  have hA : energy ν g ε x≤U^2 := (Real.sqrt_le_iff.mp hx).2
  have h := phase_norm_of_energy_le hν hg hε hA
  rw [Real.sqrt_mul (by norm_num : 0≤(2:ℝ)),Real.sqrt_sq hU] at h
  apply h.trans (max_le _ _)
  · rw [mul_div_right_comm,add_mul]; exact le_add_of_nonneg_right (by positivity)
  · rw [add_mul]; exact le_add_of_nonneg_left (by positivity)

/-- On energy-bounded sets every temperate smooth phase observable has a
Lipschitz constant with an explicit exponential envelope in the energy radius. -/
theorem temperate_energy_lipschitz {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε)
    {W : Phase n M → ℝ} (hf : Function.HasTemperateGrowth W) :
    ∃ C b : ℝ, 0≤C ∧ 0≤b ∧ ∀ U : ℝ, 0≤U → ∀ x y : Phase n M,
      Real.sqrt (energy ν g ε x)≤U → Real.sqrt (energy ν g ε y)≤U →
      |W x-W y| ≤ C*Real.exp (b*U)*dist x y := by
  obtain ⟨k,C,hC,h⟩ := hf.norm_iteratedFDeriv_le_uniform 1
  let K := Real.sqrt 2/ν+Real.sqrt 2
  have hK : 0≤K := by dsimp [K]; positivity
  refine ⟨C,(k:ℝ)*K,hC,by positivity,?_⟩
  intro U hU x y hx hy
  have mem (z : Phase n M) (hz : Real.sqrt (energy ν g ε z)≤U) :
      z ∈ Metric.closedBall 0 (K*U) := by
    rw [Metric.mem_closedBall,dist_zero_right]
    exact phase_norm_on_energy_ball hν hg hε hU z hz
  have hd (z : Phase n M) (hz : z ∈ Metric.closedBall 0 (K*U)) :
      ‖fderiv ℝ W z‖≤ C*Real.exp ((k:ℝ)*K*U) := by
    rw [Metric.mem_closedBall,dist_zero_right] at hz
    have hh := h 1 le_rfl z
    rw [norm_iteratedFDeriv_one] at hh
    apply hh.trans (mul_le_mul_of_nonneg_left _ hC)
    calc
      (1+‖z‖)^k ≤ (Real.exp (K*U))^k := by
        apply pow_le_pow_left₀ (by positivity)
        linarith only [hz,Real.add_one_le_exp (K*U)]
      _ = _ := by rw [←Real.exp_nat_mul]; congr 1; ring
  have H := (convex_closedBall (0 : Phase n M) (K*U)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hf.1.differentiable (by simp) z) hd (mem y hy) (mem x hx)
  simpa only [Real.norm_eq_abs,dist_eq_norm] using H

/-- A finite-slab bound for variations of the actual polynomial plane energy.
Only this local comparison may depend on slab size and the plane. -/
theorem planeStorage_energy_lipschitz {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε) (j : Fin n) :
    ∃ C b : ℝ, 0≤C ∧ 0≤b ∧ ∀ U : ℝ, 0≤U → ∀ x y : Phase n M,
      Real.sqrt (energy ν g ε x)≤U → Real.sqrt (energy ν g ε y)≤U →
      |planeStorage ν g ε j x-planeStorage ν g ε j y| ≤ C*Real.exp (b*U)*dist x y := by
  exact temperate_energy_lipschitz hν hg hε (planeStorage_temperate ν g ε j)

end
end SlabHeat3D
