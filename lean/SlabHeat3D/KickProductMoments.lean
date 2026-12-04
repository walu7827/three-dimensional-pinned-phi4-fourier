import SlabHeat3D.TrialKickTaylor
import Mathlib.MeasureTheory.SpecificCodomains.Pi

namespace SlabHeat3D
open MeasureTheory ProbabilityTheory Filter Set Function
open scoped NNReal ENNReal Topology
noncomputable section
variable {n M : ℕ} [NeZero M]

theorem gibbs_phase_norm_moment {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε) (k : ℕ) :
    Integrable (fun x : Phase n M => (1+‖x‖)^k) (gibbs n M ν g ε) := by
  let H := energy (n:=n) (M:=M) ν g ε
  let K := (1+1/ν)
  have hK : 0≤K := by dsimp [K]; positivity
  have hH (x) : 0≤H x := by apply le_trans _ (energy_coercive ν hg hε x); positivity
  have hi : HasTemperateGrowth (fun x => (1+H x)^k) := by
    have := phase_energy_temperate (n:=n) (M:=M) ν g ε
    change HasTemperateGrowth H at this
    fun_prop
  apply ((physical_temperate_integrable hν hg hε hi).1.const_mul ((1+K)^k)).mono'
    ((measurable_const.add measurable_id.norm).pow_const k).aestronglyMeasurable
  apply ae_of_all; intro x; rw [Real.norm_of_nonneg (by positivity),←mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  have h := phase_norm_of_energy_le hν hg hε (x:=x) (le_refl (H x))
  have hs : Real.sqrt (2*H x)≤1+H x := Real.sqrt_le_iff.mpr ⟨by positivity [hH x],by nlinarith only [sq_nonneg (H x)]⟩
  have hx : ‖x‖≤K*(1+H x) := by
    apply h.trans (max_le _ _)
    · apply (div_le_div_of_nonneg_right hs hν.le).trans
      dsimp only [K]; rw [add_mul,one_mul,one_div,mul_comm ν⁻¹,←div_eq_mul_inv]
      exact le_add_of_nonneg_left (by positivity [hH x])
    · apply hs.trans; dsimp only [K]; rw [add_mul,one_mul]; linarith only [mul_nonneg (show 0≤1/ν by positivity) (show 0≤1+H x by linarith only [hH x])]
  change 1+‖x‖≤_; nlinarith only [hx,hH x]

theorem port_kick_norm_moment (d : ℝ) (k : ℕ) :
    Integrable (fun w : BathPort M → ℝ => (1+‖scaledPortKick (n:=n) (portAmp d) w‖)^k) (reservoirNormals M) := by
  let μ := reservoirNormals M
  letI : IsProbabilityMeasure μ := by dsimp [μ,reservoirNormals]; infer_instance
  have he (i : BathPort M) : MemLp (fun w : BathPort M → ℝ => w i) (k:ℝ≥0∞) μ :=
    (memLp_id_gaussianReal' (μ:=0) (v:=1) (k:ℝ≥0∞) (by simp)).comp_measurePreserving
      (measurePreserving_eval (fun _ : BathPort M => gaussianReal 0 1) i)
  have hf : MemLp (scaledPortKick (n:=n) (portAmp d)) (k:ℝ≥0∞) μ := by
    rw [memLp_prod_iff]; constructor
    · exact (memLp_const (μ:=μ) (p:=(k:ℝ≥0∞)) (0:Field n M))
    · rw [memLp_pi_iff]; intro j
      change MemLp (fun w => (if j.1=0 then _ else 0)+(if j.1=Fin.last n then _ else 0)) _ _
      apply MemLp.add
      · split_ifs
        · exact (he (false,j.2)).const_mul _
        · exact memLp_const _
      · split_ifs
        · exact (he (true,j.2)).const_mul _
        · exact memLp_const _
  have hh := ((memLp_const (1:ℝ) : MemLp _ (k:ℝ≥0∞) μ).add hf.norm).integrable_norm_pow'
  apply hh.congr; apply ae_of_all; intro w
  change ‖1+‖scaledPortKick (n:=n) (portAmp d) w‖‖^k=_
  rw [Real.norm_of_nonneg (by positivity)]

end
end SlabHeat3D
