import SlabHeat3D.Birth215Turn
import SlabHeat3D.ThreeFreeLabels
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology NNReal ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "W" => hartreeEnergyRoot n M p zero_le_one a s
variable {R : ℝ}
local notation "μ" => volume.restrict (Icc (0:ℝ) R)
variable {X : Type} [Fintype X]
local notation "Y" => X × J × J × J

def signalMass215 (R : ℝ) (b : X → I → ℝ → ℂ) :=
  ∫ t,∑ v,cMass (fun i => b v i t) ∂volume.restrict (Icc (0:ℝ) R)

theorem signal_pos215 (R : ℝ) (b : X → I → ℝ → ℂ) : 0≤signalMass215 R b :=
  integral_nonneg fun _ => sum_nonneg fun _ _ => c_mass_nonneg _

theorem triple_mass215 (f : Y → ℂ) :
    cMass f=∑ v,cMass (fun x => f (v,x)) := by
  unfold cMass
  rw [Fintype.sum_prod_type]

omit [NeZero M] [Fintype X] in
private theorem weighted215mem {b : X → I → ℝ → ℂ} (h : ∀ v i,MemLp (b v i) 2 μ)
    {g : ℝ → ℝ} (cg : Continuous g) {H : ℝ} (hg : ∀ t ∈ Icc (0:ℝ) R,|g t|≤H)
    (v : X) (i : I) : MemLp (fun t => (g t:ℂ)*b v i t) 2 μ := by
  apply (h v i).of_le_mul (c:=H)
    ((Complex.continuous_ofReal.comp cg).aestronglyMeasurable.mul (h v i).aestronglyMeasurable)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  change ‖(g t:ℂ)*b v i t‖≤_
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hg t ht) (norm_nonneg _)

/-- Exactly (167) with an extra continuous scalar weight, before adding
any of the three matrix exponentials. -/
theorem harmonic215 (hr : 0<R) {C : ℝ} (hc : 0≤C)
    (decay : ∀ t ∈ Icc (0:ℝ) R,positionMaximum W W⁻¹ t≤C*(1+t)^(-((7:ℝ)/6)))
    {b : X → I → ℝ → ℂ} (h : ∀ v i,MemLp (b v i) 2 μ) :
    timeBound215 R (fun y : Y => threeSignal W (b y.1) y.2)
      (Real.sqrt (12*(C*(1/ν^2)^2)*signalMass215 R b)) := by
  refine ⟨fun y => three_signal_integrable W (h y.1) y.2,?_⟩
  intro g cg H hp hg
  let f := fun v i t => (g t:ℂ)*b v i t
  have hf : ∀ v i,MemLp (f v i) 2 μ := weighted215mem h cg hg
  have q : signalMass215 R f≤H^2*signalMass215 R b := by
    rw [signalMass215,signalMass215,←integral_const_mul]
    apply integral_mono_ae (integrable_finset_sum _ fun v _ => signal_energy_integrable hf v)
      ((integrable_finset_sum _ fun v _ => signal_energy_integrable h v).const_mul _)
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [mul_sum]
    apply sum_le_sum; intro v _
    unfold cMass
    rw [mul_sum]
    apply sum_le_sum; intro i _
    simp only [f,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hg t ht) 2) (sq_nonneg _)
  have eq (y : Y) (t : ℝ) :
      (g t:ℂ)*threeSignal W (b y.1) y.2 t=threeSignal W (f y.1) y.2 t := by
    simp only [threeSignal,f,mul_sum]
    exact sum_congr rfl fun _ _ => by ac_rfl
  simp_rw [eq]
  rw [cLength,triple_mass215,←Real.sqrt_sq hp,←Real.sqrt_mul (sq_nonneg _)]
  apply Real.sqrt_le_sqrt
  refine (three_free_bound p zero_le_one a s hr hc decay hf).trans ?_
  rw [mul_left_comm (H^2)]
  exact mul_le_mul_of_nonneg_left q (by positivity)

end
end SlabHeat3D.EulerSum
